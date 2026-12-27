//! Statement rewriting: scoped locals, contextual types for `let` / assignment / `return`,
//! `for` range typing, and `match` patterns renamed to their concrete variants.

use super::MonoResult;
use super::build::named;
use super::expr::FnCx;
use sal_core::ast::{AstChild, ContractClause, Expr, FnDecl, MatchArm, Param, Pattern, Stmt, TypeExpr};
use std::collections::BTreeSet;

/// Whether an inferred type spells `Secret` (MIR re-infers un-annotated `let`s from the
/// erased `secret(..)` payload, so such a binding needs its type written out).
fn spells_secret(ty: &TypeExpr) -> bool {
    match ty {
        TypeExpr::Generic { name, args } => name == "Secret" || args.iter().any(spells_secret),
        TypeExpr::Array { elem, .. } => spells_secret(elem),
        _ => false,
    }
}

fn note(name: &str, out: &mut BTreeSet<String>) {
    if name.starts_with("__sal_") {
        out.insert(name.to_string());
    }
}

// @sace-calls note
// @sace-calls stmt_names
// @sace-calls arm_names
fn expr_names(e: &Expr, out: &mut BTreeSet<String>) {
    match e {
        Expr::Var(name, _) => note(name, out),
        Expr::Closure { params, body, .. } => {
            params.iter().for_each(|p| note(&p.name, out));
            stmt_names(body, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_names(scrutinee, out);
            arm_names(arms, out);
        }
        _ => e.visit_children(|child| match child {
            AstChild::Expr(c) => expr_names(c, out),
            AstChild::Block(stmts) => stmt_names(stmts, out),
        }),
    }
}

// @sace-calls note
// @sace-calls stmt_names
fn arm_names(arms: &[MatchArm], out: &mut BTreeSet<String>) {
    for arm in arms {
        let bindings = arm.pattern.bound_names(); if !bindings.is_empty() {
            bindings.iter().for_each(|b| note(b, out));
        }
        stmt_names(&arm.body, out);
    }
}

// @sace-calls note
// @sace-calls expr_names
// @sace-calls arm_names
fn stmt_names(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for s in stmts {
        match s {
            Stmt::Let { name, value, .. } => {
                note(name, out);
                expr_names(value, out);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                note(var, out);
                expr_names(start, out);
                expr_names(end, out);
                stmt_names(body, out);
            }
            Stmt::ForEach { var, iter, body, .. } => {
                note(var, out);
                expr_names(iter, out);
                stmt_names(body, out);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                expr_names(scrutinee, out);
                arm_names(arms, out);
            }
            _ => s.visit_children(|child| match child {
                AstChild::Expr(e) => expr_names(e, out),
                AstChild::Block(body) => stmt_names(body, out),
            }),
        }
    }
}

// @sace-calls note
// @sace-calls stmt_names
/// Every `__sal_`-prefixed identifier written in a parameter list and body (nested closures
/// included): synthesized parameters and locals must never shadow or capture one.
pub(crate) fn reserved_body(params: &[Param], body: &[Stmt]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    params.iter().for_each(|p| note(&p.name, &mut out));
    stmt_names(body, &mut out);
    out
}

// @sace-calls expr_names
// @sace-calls reserved_body
/// Every `__sal_`-prefixed identifier the user wrote in `decl` (parameters, locals, pattern
/// bindings and references): synthesized locals must never shadow or capture one.
pub(crate) fn reserved_locals(decl: &FnDecl) -> BTreeSet<String> {
    let mut out = reserved_body(&decl.sig.params, &decl.body);
    for clause in &decl.contracts {
        let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _) | ContractClause::Decreases(e, _)) = clause;
        expr_names(e, &mut out);
    }
    stmt_names(&decl.body, &mut out);
    out
}

impl FnCx<'_> {
    /// A nested block with its own scope.
    // @sace-calls pop_scope
    // @sace-calls push_scope
    // @sace-calls stmts
    pub(crate) fn block(&mut self, body: &[Stmt]) -> MonoResult<Vec<Stmt>> {
        self.push_scope();
        let out = self.stmts(body);
        self.pop_scope();
        out
    }

    /// Statements in the current scope.
    // @sace-calls stmts_then
    pub(crate) fn stmts(&mut self, body: &[Stmt]) -> MonoResult<Vec<Stmt>> {
        self.stmts_then(body, &[])
    }

    /// Statements in the current scope, followed in the same block by `after` (rewritten by
    /// the caller): a `let`-bound closure may become statically known (`closures_let`).
    // @sace-calls emit_stmt
    // @sace-calls ends_with_exit
    // @sace-calls let_known
    // @sace-calls unwind_scope
    pub(crate) fn stmts_then(&mut self, body: &[Stmt], after: &[Stmt]) -> MonoResult<Vec<Stmt>> {
        let mut out = Vec::with_capacity(body.len());
        for (i, s) in body.iter().enumerate() {
            if !self.let_known(s, body.get(i + 1..).unwrap_or_default(), after)? {
                self.emit_stmt(s, &mut out)?;
            }
        }
        if after.is_empty() && !super::defer::ends_with_exit(&out) {
            out.extend(self.unwind_scope());
        }
        Ok(out)
    }

    // @sace-calls enter
    // @sace-calls leave
    // @sace-calls stmt_inner
    // @sace-calls emit_stmt_inner
pub(crate) fn emit_stmt(&mut self, s: &Stmt, out: &mut Vec<Stmt>) -> MonoResult<()> {
        self.enter()?;
        let res = self.emit_stmt_inner(s, out);
        self.leave();
        res
    }

    // @sace-calls arm
    // @sace-calls bind
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls for_range
    // @sace-calls is_generic_decl
    // @sace-calls lower_ty
    // @sace-calls named
    // @sace-calls sub
    // @sace-calls arm
// @sace-calls block
// @sace-calls expr
// @sace-calls for_range
// @sace-calls has_any_defer
// @sace-calls has_loop_defer
// @sace-calls push_defer
// @sace-calls spells_secret
// @sace-calls unwind_all
// @sace-calls unwind_loop
fn emit_stmt_inner(&mut self, s: &Stmt, out: &mut Vec<Stmt>) -> MonoResult<()> {
        match s {
            Stmt::Let { mutable, name, ty, value, span } => {
                // A destructure (`let R(f: x) = take r`) annotates its `$take` binding with the
                // bare record name; for a generic `R` the value's instance type is the real one.
                let bare_generic = |t: &TypeExpr| matches!(t, TypeExpr::Named(n) if self.m.is_generic_decl(n));
                let declared = ty.as_ref().map(|t| self.sub(t)).filter(|t| !bare_generic(t));
                let (value, actual) = self.expr(value, declared.as_ref())?;
                let lowered = match &declared {
                    Some(t) => Some(self.m.lower_ty(t)?),
                    None if spells_secret(&actual) || self.m.table.is_refined_alias(&actual) => Some(self.m.lower_ty(&actual)?),
                    None => None,
                };
                // @sace-calls bind_local
                let emitted = self.bind_local(name, declared.unwrap_or(actual));
                out.push(Stmt::Let { mutable: *mutable, name: emitted, ty: lowered, value, span: *span });
            }
            Stmt::Assign { target, value, span } => {
                let (target, ty) = self.expr(target, None)?;
                let (value, _) = self.expr(value, Some(&ty))?;
                out.push(Stmt::Assign { target, value, span: *span });
            }
            Stmt::If { cond, then_body, else_body, span } => out.push(Stmt::If {
                cond: self.expr(cond, Some(&named("Bool")))?.0,
                then_body: self.block(then_body)?,
                else_body: self.block(else_body)?,
                span: *span,
            }),
            Stmt::IfLet { .. } => return Err(self.err("`if let` is not lowered in monomorphization")),
            Stmt::While { cond, body, span } => {
                let cond = self.expr(cond, Some(&named("Bool")))?.0;
                self.loop_defer_depths.push(self.defers.len());
                let body = self.block(body);
                self.loop_defer_depths.pop();
                out.push(Stmt::While { cond, body: body?, span: *span });
            }
            Stmt::ForRange { var, start, end, body, span } => out.push(self.for_range(var, start, end, body, *span)?),
            // @sace-calls for_each
            Stmt::ForEach { var, iter, body, span } => self.for_each(var, iter, body, *span, out)?,
            Stmt::Unsafe { body, span } => out.push(Stmt::Unsafe { body: self.block(body)?, span: *span }),
            Stmt::Defer { body, .. } => {
                let lowered = self.block(body)?;
                self.push_defer(lowered);
            }
            Stmt::Fiber(fiber) => return Err(self.err(format!("Stage 0 cannot compile `{}`; build it with `sal3`", fiber.kind.word()))),
            Stmt::Break(_) | Stmt::Continue(_) => {
                if self.has_loop_defer() { out.extend(self.unwind_loop()); }
                out.push(s.clone());
            }
            Stmt::Match { scrutinee, arms, span } => {
                let (scrutinee, ty) = self.expr(scrutinee, None)?;
                let mut lowered = Vec::with_capacity(arms.len());
                for arm in arms { lowered.push(self.arm(arm, &ty, None)?.0); }
                out.push(Stmt::Match { scrutinee, arms: lowered, span: *span });
            }
            Stmt::Return { value, span } => {
                let ret = self.ret.clone();
                let val = match value { Some(v) => Some(self.expr(v, Some(&ret))?), None => None };
                if self.has_any_defer() {
                    match val {
                        Some((expr, et)) if et != named("Unit") => {
                            let tmp = self.fresh();
                            let ty = self.m.lower_ty(&et)?;
                            out.push(Stmt::Let { mutable: false, name: tmp.clone(), ty: Some(ty), value: expr, span: *span });
                            out.extend(self.unwind_all());
                            out.push(Stmt::Return { value: Some(Expr::Var(tmp, *span)), span: *span });
                        }
                        Some((expr, _)) => {
                            out.push(Stmt::Expr { expr, span: *span });
                            out.extend(self.unwind_all());
                            out.push(Stmt::Return { value: None, span: *span });
                        }
                        None => {
                            out.extend(self.unwind_all());
                            out.push(Stmt::Return { value: None, span: *span });
                        }
                    }
                } else {
                    out.push(Stmt::Return { value: val.map(|(e, _)| e), span: *span });
                }
            }
            Stmt::Expr { expr, span } => out.push(Stmt::Expr { expr: self.expr(expr, None)?.0, span: *span }),
        }
        Ok(())
    }

    /// `for var in start..end`: an untyped literal bound takes the other bound's type.
    // @sace-calls bind
    // @sace-calls expr
    // @sace-calls pop_scope
    // @sace-calls push_scope
    // @sace-calls stmts
    fn for_range(&mut self, var: &str, start: &Expr, end: &Expr, body: &[Stmt], span: sal_core::ast::Span) -> MonoResult<Stmt> {
        let (start, end, ty) = if start.is_untyped_numeric() && !end.is_untyped_numeric() {
            let (e, et) = self.expr(end, None)?;
            let (s, _) = self.expr(start, Some(&et))?;
            (s, e, et)
        } else {
            let (s, st) = self.expr(start, None)?;
            let (e, _) = self.expr(end, Some(&st))?;
            (s, e, st)
        };
        self.loop_defer_depths.push(self.defers.len());
        self.push_scope();
        // @sace-calls bind_local
        let emitted = self.bind_local(var, ty);
        let body = self.stmts(body);
        self.pop_scope();
        self.loop_defer_depths.pop();
        Ok(Stmt::ForRange { var: emitted, start, end, body: body?, span })
    }

    /// `for var in collection`: desugars `Array<T, N>`, `List<T>`, and `Slice<T>` to a counted
    /// `ForRange` with hygienic temps so every downstream pass and target handles it uniformly.
    // @sace-calls bind_local
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls fresh
    // @sace-calls lower_ty
    // @sace-calls pop_scope
    // @sace-calls push_scope
    // @sace-calls stmts
    fn for_each(
        &mut self,
        var: &str,
        iter: &Expr,
        body: &[Stmt],
        span: sal_core::ast::Span,
        out: &mut Vec<Stmt>,
    ) -> MonoResult<()> {
        enum Kind {
            Array(usize),
            List,
            Slice,
        }
        let (lowered_iter, iter_ty) = self.expr(iter, None)?;
        let (elem_ty, kind) = match &iter_ty {
            TypeExpr::Array { elem, size } => ((**elem).clone(), Kind::Array(*size)),
            TypeExpr::Generic { name, args } if name == "List" && args.len() == 1 => (args[0].clone(), Kind::List),
            TypeExpr::Generic { name, args } if name == "Slice" && args.len() == 1 => (args[0].clone(), Kind::Slice),
            other => {
                return Err(self.err(format!(
                    "cannot iterate over `{other}` with `for ... in`; expected Array, List, or Slice"
                )));
            }
        };
        let iter_expr = if matches!(&lowered_iter, Expr::Var(..)) {
            lowered_iter
        } else {
            let iter_tmp = self.fresh();
            let ty = self.m.lower_ty(&iter_ty)?;
            out.push(Stmt::Let { mutable: false, name: iter_tmp.clone(), ty: Some(ty), value: lowered_iter, span });
            Expr::Var(iter_tmp, span)
        };
        let read_arg = |expr: Expr| sal_core::ast::CallArg {
            mode: sal_core::ast::ParamMode::Read,
            name: None,
            expr,
            span,
        };
        let start = Expr::IntLit(0, span);
        let (end, get_fn) = match kind {
            Kind::Array(size) => (
                Expr::IntLit(
                    i128::try_from(size).map_err(|_| self.err("array length overflows Int"))?,
                    span,
                ),
                "arrayGet",
            ),
            Kind::List => (
                Expr::Call {
                    callee: "listLength".to_string(),
                    args: vec![read_arg(iter_expr.clone())],
                    type_args: Vec::new(),
                    span,
                },
                "listGet",
            ),
            Kind::Slice => (
                Expr::Call {
                    callee: "sliceLength".to_string(),
                    args: vec![read_arg(iter_expr.clone())],
                    type_args: Vec::new(),
                    span,
                },
                "sliceGet",
            ),
        };
        let idx_name = self.fresh();
        self.loop_defer_depths.push(self.defers.len());
        self.push_scope();
        let emitted = self.bind_local(var, elem_ty.clone());
        let elem_expr = Expr::Call {
            callee: get_fn.to_string(),
            args: vec![read_arg(iter_expr), read_arg(Expr::Var(idx_name.clone(), span))],
            type_args: Vec::new(),
            span,
        };
        let lowered_elem_ty = self.m.lower_ty(&elem_ty)?;
        let mut lowered_body = vec![Stmt::Let {
            mutable: false,
            name: emitted,
            ty: Some(lowered_elem_ty),
            value: elem_expr,
            span,
        }];
        let rest = self.stmts(body);
        self.pop_scope();
        self.loop_defer_depths.pop();
        lowered_body.extend(rest?);
        out.push(Stmt::ForRange { var: idx_name, start, end, body: lowered_body, span });
        Ok(())
    }

    /// A pattern over scrutinee type `scr` renamed to concrete variants, with the payload
    /// bindings it introduces (`_` binds nothing).
    // @sace-calls new
    // @sace-calls variant_fields
    // @sace-calls variant_target
    pub(crate) fn pattern(&mut self, pattern: &Pattern, scr: &TypeExpr) -> MonoResult<(Pattern, Vec<(String, TypeExpr)>)> {
        let Pattern::Variant { name, patterns } = pattern else {
            return Ok((pattern.clone(), Vec::new()));
        };
        let Some(bindings) = Pattern::flat_variant_bindings(patterns) else {
            return Ok((pattern.clone(), Vec::new()));
        };
        let resolved = self.m.table.choice_instance(scr).and_then(|(owner, variants)|
            variants.into_iter().find(|v| sal_core::ast::matches_variant(&owner, &v.name, name)));
        let name = resolved.as_ref().map_or(name, |v| &v.name);
        let fields = self.m.variant_fields(scr, name)?;
        let target = self.m.variant_target(scr, name)?;
        let binds = bindings
            .iter()
            .zip(fields)
            .filter(|(b, _)| b.as_str() != "_")
            .map(|(b, ty)| (b.clone(), ty))
            .collect();
        Ok((Pattern::Variant { name: target, patterns: patterns.clone() }, binds))
    }
}

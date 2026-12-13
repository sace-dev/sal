//! Statement rewriting: scoped locals, contextual types for `let` / assignment / `return`,
//! `for` range typing, and `match` patterns renamed to their concrete variants.

use super::MonoResult;
use super::build::named;
use super::expr::FnCx;
use sal_core::ast::{ContractClause, Expr, FnDecl, MatchArm, Param, Pattern, Stmt, TypeExpr};
use std::collections::BTreeSet;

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
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
        Expr::Closure { params, body, .. } => {
            params.iter().for_each(|p| note(&p.name, out));
            stmt_names(body, out);
        }
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => {
            expr_names(expr, out);
        }
        Expr::FieldAccess { base, .. } => expr_names(base, out),
        Expr::Binary { lhs, rhs, .. } => {
            expr_names(lhs, out);
            expr_names(rhs, out);
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|x| expr_names(x, out)),
        Expr::Call { args, .. } => args.iter().for_each(|a| expr_names(&a.expr, out)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            expr_names(receiver, out);
            args.iter().for_each(|a| expr_names(&a.expr, out));
        }
        Expr::If { cond, then_body, else_body, .. } => {
            expr_names(cond, out);
            stmt_names(then_body, out);
            stmt_names(else_body, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            expr_names(scrutinee, out);
            arm_names(arms, out);
        }
    }
}

// @sace-calls note
// @sace-calls stmt_names
fn arm_names(arms: &[MatchArm], out: &mut BTreeSet<String>) {
    for arm in arms {
        if let Pattern::Variant { bindings, .. } = &arm.pattern {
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
            Stmt::Assign { target, value, .. } => {
                expr_names(target, out);
                expr_names(value, out);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                expr_names(cond, out);
                stmt_names(then_body, out);
                stmt_names(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                expr_names(cond, out);
                stmt_names(body, out);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                note(var, out);
                expr_names(start, out);
                expr_names(end, out);
                stmt_names(body, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) | Stmt::Return { value: None, .. } => {}
            Stmt::Match { scrutinee, arms, .. } => {
                expr_names(scrutinee, out);
                arm_names(arms, out);
            }
            Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => expr_names(e, out),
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
        let (ContractClause::Requires(e, _) | ContractClause::Ensures(e, _)) = clause;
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
    // @sace-calls let_known
    // @sace-calls stmt
    pub(crate) fn stmts_then(&mut self, body: &[Stmt], after: &[Stmt]) -> MonoResult<Vec<Stmt>> {
        let mut out = Vec::with_capacity(body.len());
        for (i, s) in body.iter().enumerate() {
            if !self.let_known(s, body.get(i + 1..).unwrap_or_default(), after)? {
                out.push(self.stmt(s)?);
            }
        }
        Ok(out)
    }

    // @sace-calls enter
    // @sace-calls leave
    // @sace-calls stmt_inner
    pub(crate) fn stmt(&mut self, s: &Stmt) -> MonoResult<Stmt> {
        self.enter()?;
        let out = self.stmt_inner(s);
        self.leave();
        out
    }

    // @sace-calls arm
    // @sace-calls bind
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls for_range
    // @sace-calls lower_ty
    // @sace-calls named
    // @sace-calls sub
    fn stmt_inner(&mut self, s: &Stmt) -> MonoResult<Stmt> {
        Ok(match s {
            Stmt::Let { mutable, name, ty, value, span } => {
                let declared = ty.as_ref().map(|t| self.sub(t));
                let (value, actual) = self.expr(value, declared.as_ref())?;
                let lowered = match &declared {
                    Some(t) => Some(self.m.lower_ty(t)?),
                    None => None,
                };
                self.bind(name, declared.unwrap_or(actual));
                Stmt::Let { mutable: *mutable, name: name.clone(), ty: lowered, value, span: *span }
            }
            Stmt::Assign { target, value, span } => {
                let (target, ty) = self.expr(target, None)?;
                let (value, _) = self.expr(value, Some(&ty))?;
                Stmt::Assign { target, value, span: *span }
            }
            Stmt::If { cond, then_body, else_body, span } => Stmt::If {
                cond: self.expr(cond, Some(&named("Bool")))?.0,
                then_body: self.block(then_body)?,
                else_body: self.block(else_body)?,
                span: *span,
            },
            Stmt::While { cond, body, span } => {
                Stmt::While { cond: self.expr(cond, Some(&named("Bool")))?.0, body: self.block(body)?, span: *span }
            }
            Stmt::ForRange { var, start, end, body, span } => self.for_range(var, start, end, body, *span)?,
            Stmt::Break(_) | Stmt::Continue(_) => s.clone(),
            Stmt::Match { scrutinee, arms, span } => {
                let (scrutinee, ty) = self.expr(scrutinee, None)?;
                let mut out = Vec::with_capacity(arms.len());
                for arm in arms {
                    out.push(self.arm(arm, &ty, None)?.0);
                }
                Stmt::Match { scrutinee, arms: out, span: *span }
            }
            Stmt::Return { value, span } => {
                let ret = self.ret.clone();
                let value = match value {
                    Some(v) => Some(self.expr(v, Some(&ret))?.0),
                    None => None,
                };
                Stmt::Return { value, span: *span }
            }
            Stmt::Expr { expr, span } => Stmt::Expr { expr: self.expr(expr, None)?.0, span: *span },
        })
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
        self.push_scope();
        self.bind(var, ty);
        let body = self.stmts(body);
        self.pop_scope();
        Ok(Stmt::ForRange { var: var.to_string(), start, end, body: body?, span })
    }

    /// A pattern over scrutinee type `scr` renamed to concrete variants, with the payload
    /// bindings it introduces (`_` binds nothing).
    // @sace-calls new
    // @sace-calls variant_fields
    // @sace-calls variant_target
    pub(crate) fn pattern(&mut self, pattern: &Pattern, scr: &TypeExpr) -> MonoResult<(Pattern, Vec<(String, TypeExpr)>)> {
        let Pattern::Variant { name, bindings } = pattern else {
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
        Ok((Pattern::Variant { name: target, bindings: bindings.clone() }, binds))
    }
}

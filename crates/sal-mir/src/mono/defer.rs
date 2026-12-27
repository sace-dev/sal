//! Lexical `defer` desugaring in monomorphized AST (`FnCx`).

use super::MonoResult;
use super::build::named;
use super::expr::FnCx;
use sal_core::ast::{Expr, MatchArm, Pattern, Stmt, TypeExpr};
use std::collections::BTreeMap;

/// Renames locals bound inside `body` so instantiating a `defer` at multiple exits is collision-free.
struct Alpha<'a, 'm> {
    cx: &'a mut FnCx<'m>,
    scopes: Vec<BTreeMap<String, String>>,
}

impl Alpha<'_, '_> {
    fn resolve(&self, name: &str) -> Option<&str> {
        self.scopes.iter().rev().find_map(|s| s.get(name).map(String::as_str))
    }

    fn bind(&mut self, name: &str) -> String {
        let fresh = self.cx.fresh();
        if let Some(top) = self.scopes.last_mut() {
            top.insert(name.to_string(), fresh.clone());
        }
        fresh
    }

    fn expr(&mut self, e: &Expr) -> Expr {
        match e {
            Expr::Var(n, span) => Expr::Var(self.resolve(n).unwrap_or(n).to_string(), *span),
            Expr::Unary { op, expr, span } => Expr::Unary { op: *op, expr: Box::new(self.expr(expr)), span: *span },
            Expr::Binary { op, lhs, rhs, span } => {
                Expr::Binary { op: *op, lhs: Box::new(self.expr(lhs)), rhs: Box::new(self.expr(rhs)), span: *span }
            }
            Expr::FieldAccess { base, field, span } => {
                Expr::FieldAccess { base: Box::new(self.expr(base)), field: field.clone(), span: *span }
            }
            Expr::Cast { expr, ty, span } => {
                Expr::Cast { expr: Box::new(self.expr(expr)), ty: ty.clone(), span: *span }
            }
            Expr::UnitWrap { expr, unit, span } => {
                Expr::UnitWrap { expr: Box::new(self.expr(expr)), unit: unit.clone(), span: *span }
            }
            Expr::Try { expr, span } => Expr::Try { expr: Box::new(self.expr(expr)), span: *span },
            Expr::Old { expr, span } => Expr::Old { expr: Box::new(self.expr(expr)), span: *span },
            Expr::ArrayLit { elements, repeat, span } => Expr::ArrayLit {
                elements: elements.iter().map(|el| self.expr(el)).collect(),
                repeat: *repeat,
                span: *span,
            },
            Expr::Call { callee, type_args, args, span } => {
                let quant = matches!(callee.as_str(), "$spec.forall" | "$spec.exists");
                let args = args.iter().map(|a| {
                    if quant && let Some(v) = &a.name {
                        let mut m = BTreeMap::new();
                        m.insert(v.clone(), v.clone());
                        self.scopes.push(m);
                        let e = self.expr(&a.expr);
                        self.scopes.pop();
                        sal_core::ast::CallArg { expr: e, ..a.clone() }
                    } else {
                        sal_core::ast::CallArg { expr: self.expr(&a.expr), ..a.clone() }
                    }
                }).collect();
                Expr::Call { callee: callee.clone(), type_args: type_args.clone(), args, span: *span }
            }
            Expr::Closure { params, ret_type, effects, body, span } => {
                self.scopes.push(params.iter().map(|p| (p.name.clone(), p.name.clone())).collect());
                let body = self.stmts(body);
                self.scopes.pop();
                Expr::Closure { params: params.clone(), ret_type: ret_type.clone(), effects: effects.clone(), body, span: *span }
            }
            Expr::MethodCall { receiver, method, args, span } => Expr::MethodCall {
                receiver: Box::new(self.expr(receiver)),
                method: method.clone(),
                args: args.iter().map(|a| sal_core::ast::CallArg { expr: self.expr(&a.expr), ..a.clone() }).collect(),
                span: *span,
            },
            Expr::CallExpr { callee, args, span } => Expr::CallExpr {
                callee: Box::new(self.expr(callee)),
                args: args.iter().map(|a| sal_core::ast::CallArg { expr: self.expr(&a.expr), ..a.clone() }).collect(),
                span: *span,
            },
            Expr::If { cond, then_body, else_body, span } => Expr::If {
                cond: Box::new(self.expr(cond)),
                then_body: self.block(then_body),
                else_body: self.block(else_body),
                span: *span,
            },
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                let scrutinee = Box::new(self.expr(scrutinee));
                self.scopes.push(BTreeMap::new());
                let pattern = Box::new(pattern.map_bindings(&mut |b| if b == "_" { b.to_string() } else { self.bind(b) }));
                let then_body = self.stmts(then_body);
                self.scopes.pop();
                Expr::IfLet { pattern, scrutinee, then_body, else_body: self.block(else_body), span: *span }
            }
            Expr::Match { scrutinee, arms, span } => Expr::Match {
                scrutinee: Box::new(self.expr(scrutinee)),
                arms: arms.iter().map(|a| self.arm(a)).collect(),
                span: *span,
            },
            _ => e.clone(),
        }
    }

    fn arm(&mut self, arm: &MatchArm) -> MatchArm {
        self.scopes.push(BTreeMap::new());
        let pattern = arm.pattern.map_bindings(&mut |b| if b == "_" { b.to_string() } else { self.bind(b) });
        let guard = arm.guard.as_ref().map(|g| self.expr(g));
        let body = self.stmts(&arm.body);
        self.scopes.pop();
        MatchArm { pattern, guard, body, span: arm.span }
    }

    fn block(&mut self, stmts: &[Stmt]) -> Vec<Stmt> {
        self.scopes.push(BTreeMap::new());
        let out = self.stmts(stmts);
        self.scopes.pop();
        out
    }

    fn stmts(&mut self, stmts: &[Stmt]) -> Vec<Stmt> {
        stmts.iter().map(|s| match s {
            Stmt::Let { mutable, name, ty, value, span } => {
                let value = self.expr(value);
                let fresh = self.bind(name);
                Stmt::Let { mutable: *mutable, name: fresh, ty: ty.clone(), value, span: *span }
            }
            Stmt::Assign { target, value, span } => {
                Stmt::Assign { target: self.expr(target), value: self.expr(value), span: *span }
            }
            Stmt::If { cond, then_body, else_body, span } => Stmt::If {
                cond: self.expr(cond),
                then_body: self.block(then_body),
                else_body: self.block(else_body),
                span: *span,
            },
            Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                let scrutinee = self.expr(scrutinee);
                self.scopes.push(BTreeMap::new());
                let pattern = pattern.map_bindings(&mut |b| if b == "_" { b.to_string() } else { self.bind(b) });
                let then_body = self.stmts(then_body);
                self.scopes.pop();
                Stmt::IfLet { pattern, scrutinee, then_body, else_body: self.block(else_body), span: *span }
            }
            Stmt::While { cond, body, span } => Stmt::While { cond: self.expr(cond), body: self.block(body), span: *span },
            Stmt::ForRange { var, start, end, body, span } => {
                let (start, end) = (self.expr(start), self.expr(end));
                self.scopes.push(BTreeMap::new());
                let v = self.bind(var);
                let body = self.stmts(body);
                self.scopes.pop();
                Stmt::ForRange { var: v, start, end, body, span: *span }
            }
            Stmt::ForEach { var, iter, body, span } => {
                let iter = self.expr(iter);
                self.scopes.push(BTreeMap::new());
                let v = self.bind(var);
                let body = self.stmts(body);
                self.scopes.pop();
                Stmt::ForEach { var: v, iter, body, span: *span }
            }
            Stmt::Match { scrutinee, arms, span } => {
                Stmt::Match { scrutinee: self.expr(scrutinee), arms: arms.iter().map(|a| self.arm(a)).collect(), span: *span }
            }
            Stmt::Return { value, span } => Stmt::Return { value: value.as_ref().map(|v| self.expr(v)), span: *span },
            Stmt::Expr { expr, span } => Stmt::Expr { expr: self.expr(expr), span: *span },
            other => other.clone(),
        }).collect()
    }
}

pub(crate) fn ends_with_exit(stmts: &[Stmt]) -> bool {
    match stmts.last() {
        Some(Stmt::Return { .. } | Stmt::Break(_) | Stmt::Continue(_)) => true,
        Some(Stmt::If { then_body, else_body, .. } | Stmt::IfLet { then_body, else_body, .. }) => ends_with_exit(then_body) && ends_with_exit(else_body),
        Some(Stmt::Match { arms, .. }) => !arms.is_empty() && arms.iter().all(|a| ends_with_exit(&a.body)),
        _ => false,
    }
}

impl FnCx<'_> {
    pub(crate) fn push_defer(&mut self, body: Vec<Stmt>) {
        if let Some(top) = self.defers.last_mut() {
            top.push(body);
        }
    }

    pub(crate) fn has_any_defer(&self) -> bool {
        self.defers.iter().any(|f| !f.is_empty())
    }

    pub(crate) fn has_loop_defer(&self) -> bool {
        self.loop_defer_depths.last().is_some_and(|&d| self.defers[d..].iter().any(|f| !f.is_empty()))
    }

    fn instantiate_from(&mut self, start_depth: usize) -> Vec<Stmt> {
        let bodies: Vec<Vec<Stmt>> = self.defers[start_depth..]
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev())
            .cloned()
            .collect();
        let mut out = Vec::new();
        for body in bodies {
            let mut alpha = Alpha { cx: self, scopes: vec![BTreeMap::new()] };
            out.extend(alpha.stmts(&body));
        }
        out
    }

    pub(crate) fn unwind_scope(&mut self) -> Vec<Stmt> {
        let depth = self.defers.len().saturating_sub(1);
        self.instantiate_from(depth)
    }

    pub(crate) fn unwind_loop(&mut self) -> Vec<Stmt> {
        let Some(&depth) = self.loop_defer_depths.last() else { return Vec::new() };
        self.instantiate_from(depth)
    }

    pub(crate) fn unwind_all(&mut self) -> Vec<Stmt> {
        self.instantiate_from(0)
    }

    // @sace-calls emit_stmt
    // @sace-calls expr
    pub(crate) fn finish_value_tail(&mut self, stmts: &mut Vec<Stmt>, tail: &Stmt, exp: Option<&TypeExpr>) -> MonoResult<Option<TypeExpr>> {
        if let Stmt::Expr { expr, span } = tail {
            let (x, ty) = self.expr(expr, exp)?;
            let diverges = ty == named("Never");
            if !diverges && self.defers.last().is_some_and(|f| !f.is_empty()) {
                if ty == named("Unit") {
                    stmts.push(Stmt::Expr { expr: x, span: *span });
                    stmts.extend(self.unwind_scope());
                    stmts.push(Stmt::Expr { expr: Expr::Var("Unit".to_string(), *span), span: *span });
                } else {
                    let tmp = self.fresh();
                    let lowered = self.m.lower_ty(&ty)?;
                    stmts.push(Stmt::Let { mutable: false, name: tmp.clone(), ty: Some(lowered), value: x, span: *span });
                    stmts.extend(self.unwind_scope());
                    stmts.push(Stmt::Expr { expr: Expr::Var(tmp, *span), span: *span });
                }
            } else {
                stmts.push(Stmt::Expr { expr: x, span: *span });
            }
            return Ok((!diverges).then_some(ty));
        }
        self.emit_stmt(tail, stmts)?;
        if !ends_with_exit(stmts) {
            stmts.extend(self.unwind_scope());
        }
        Ok(None)
    }
}

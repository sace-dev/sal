//! Capture-avoiding AST substitution of `self` in refined integer predicates.
//!
//! Covers every `Expr`, `Stmt`, and `Pattern` variant, respects lexical shadowing
//! (`let`, `for`, `match` `Pattern::Variant` bindings, and `Closure` parameters),
//! and alpha-renames inner binders whenever they would otherwise capture a free
//! variable of the replacement expression.

use sal_core::ast::{CallArg, Expr, MatchArm, Param, Pattern, Span, Stmt};
use std::collections::{BTreeMap, BTreeSet};

struct SubstCtx {
    rep_vars: BTreeSet<String>,
    used: BTreeSet<String>,
    next_id: usize,
}

impl SubstCtx {
    fn new(expr: &Expr, rep: &Expr) -> Self {
        let mut rep_vars = BTreeSet::new();
        collect_expr_names(rep, &mut rep_vars);
        let mut used = rep_vars.clone();
        collect_expr_names(expr, &mut used);
        Self { rep_vars, used, next_id: 0 }
    }

    fn fresh(&mut self, base: &str) -> String {
        loop {
            let cand = format!("$ref_{base}_{}", self.next_id);
            self.next_id += 1;
            if self.used.insert(cand.clone()) {
                return cand;
            }
        }
    }

    /// Rewrites a single binder `name` in `env`:
    /// - if `name == "_"` it is left alone;
    /// - if `env` still maps `"self"` and `name` occurs in `rep_vars`, alpha-renames `name`
    ///   to a fresh identifier and records `name -> Var(fresh)` in `env`;
    /// - otherwise removes `name` from `env` (respecting shadowing).
    fn bind_name(&mut self, name: &str, span: Span, env: &mut BTreeMap<String, Expr>) -> String {
        if name == "_" {
            return "_".to_string();
        }
        if name != "self" && env.contains_key("self") && self.rep_vars.contains(name) {
            let fresh = self.fresh(name);
            env.insert(name.to_string(), Expr::Var(fresh.clone(), span));
            fresh
        } else {
            env.remove(name);
            name.to_string()
        }
    }

    fn args(&mut self, args: &[CallArg], env: &BTreeMap<String, Expr>) -> Vec<CallArg> {
        args.iter().map(|a| CallArg { expr: self.expr(&a.expr, env), ..a.clone() }).collect()
    }

    fn arms(&mut self, arms: &[MatchArm], env: &BTreeMap<String, Expr>) -> Vec<MatchArm> {
        arms.iter()
            .map(|arm| {
                let mut arm_env = env.clone();
                let pattern = arm.pattern.map_bindings(&mut |b| self.bind_name(b, arm.span, &mut arm_env));
                let guard = arm.guard.as_ref().map(|g| self.expr(g, &arm_env));
                MatchArm { pattern, guard, body: self.stmts(&arm.body, &arm_env), span: arm.span }
            })
            .collect()
    }

    fn stmts(&mut self, stmts: &[Stmt], outer_env: &BTreeMap<String, Expr>) -> Vec<Stmt> {
        if outer_env.is_empty() {
            return stmts.to_vec();
        }
        let mut env = outer_env.clone();
        let mut out = Vec::with_capacity(stmts.len());
        for stmt in stmts {
            if env.is_empty() {
                out.push(stmt.clone());
                continue;
            }
            out.push(match stmt {
                Stmt::Let { mutable, name, ty, value, span } => {
                    let value = self.expr(value, &env);
                    let new_name = self.bind_name(name, *span, &mut env);
                    Stmt::Let { mutable: *mutable, name: new_name, ty: ty.clone(), value, span: *span }
                }
                Stmt::Assign { target, value, span } => Stmt::Assign {
                    target: self.expr(target, &env),
                    value: self.expr(value, &env),
                    span: *span,
                },
                Stmt::If { cond, then_body, else_body, span } => Stmt::If {
                    cond: self.expr(cond, &env),
                    then_body: self.stmts(then_body, &env),
                    else_body: self.stmts(else_body, &env),
                    span: *span,
                },
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                    let mut inner = env.clone();
                    let pattern = pattern.map_bindings(&mut |b| self.bind_name(b, *span, &mut inner));
                    Stmt::IfLet { pattern, scrutinee: self.expr(scrutinee, &env), then_body: self.stmts(then_body, &inner), else_body: self.stmts(else_body, &env), span: *span }
                }
                Stmt::While { cond, body, span } => Stmt::While {
                    cond: self.expr(cond, &env),
                    body: self.stmts(body, &env),
                    span: *span,
                },
                Stmt::ForRange { var, start, end, body, span } => {
                    let start = self.expr(start, &env);
                    let end = self.expr(end, &env);
                    let mut body_env = env.clone();
                    let new_var = self.bind_name(var, *span, &mut body_env);
                    Stmt::ForRange { var: new_var, start, end, body: self.stmts(body, &body_env), span: *span }
                }
                Stmt::ForEach { var, iter, body, span } => {
                    let iter = self.expr(iter, &env);
                    let mut body_env = env.clone();
                    let new_var = self.bind_name(var, *span, &mut body_env);
                    Stmt::ForEach { var: new_var, iter, body: self.stmts(body, &body_env), span: *span }
                }
                Stmt::Match { scrutinee, arms, span } => Stmt::Match {
                    scrutinee: self.expr(scrutinee, &env),
                    arms: self.arms(arms, &env),
                    span: *span,
                },
                Stmt::Defer { body, span } => Stmt::Defer { body: self.stmts(body, &env), span: *span },
                Stmt::Unsafe { body, span } => Stmt::Unsafe { body: self.stmts(body, &env), span: *span },
                Stmt::Return { value, span } => Stmt::Return { value: value.as_ref().map(|v| self.expr(v, &env)), span: *span },
                Stmt::Expr { expr, span } => Stmt::Expr { expr: self.expr(expr, &env), span: *span },
                // Monomorphization rejects these, so no copy of one is ever lowered.
                Stmt::Fiber(_) => stmt.clone(),
                Stmt::Break(s) => Stmt::Break(*s),
                Stmt::Continue(s) => Stmt::Continue(*s),
            });
        }
        out
    }

    fn expr(&mut self, expr: &Expr, env: &BTreeMap<String, Expr>) -> Expr {
        if env.is_empty() {
            return expr.clone();
        }
        match expr {
            Expr::Var(n, _) => env.get(n).cloned().unwrap_or_else(|| expr.clone()),
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => expr.clone(),
            Expr::UnitWrap { expr: e, unit, span } => Expr::UnitWrap { expr: Box::new(self.expr(e, env)), unit: unit.clone(), span: *span },
            Expr::Cast { expr: e, ty, span } => Expr::Cast { expr: Box::new(self.expr(e, env)), ty: ty.clone(), span: *span },
            Expr::Unary { op, expr: e, span } => Expr::Unary { op: *op, expr: Box::new(self.expr(e, env)), span: *span },
            Expr::Binary { op, lhs, rhs, span } => Expr::Binary {
                op: *op,
                lhs: Box::new(self.expr(lhs, env)),
                rhs: Box::new(self.expr(rhs, env)),
                span: *span,
            },
            Expr::FieldAccess { base, field, span } => Expr::FieldAccess {
                base: Box::new(self.expr(base, env)),
                field: field.clone(),
                span: *span,
            },
            Expr::Call { callee, args, type_args, span } => {
                let new_callee = match env.get(callee) {
                    Some(Expr::Var(renamed, _)) => renamed.clone(),
                    _ => callee.clone(),
                };
                Expr::Call { callee: new_callee, args: self.args(args, env), type_args: type_args.clone(), span: *span }
            }
            Expr::MethodCall { receiver, method, args, span } => Expr::MethodCall {
                receiver: Box::new(self.expr(receiver, env)),
                method: method.clone(),
                args: self.args(args, env),
                span: *span,
            },
            Expr::CallExpr { callee, args, span } => Expr::CallExpr {
                callee: Box::new(self.expr(callee, env)),
                args: self.args(args, env),
                span: *span,
            },
            Expr::Old { expr: e, span } => Expr::Old { expr: Box::new(self.expr(e, env)), span: *span },
            Expr::Try { expr: e, span } => Expr::Try { expr: Box::new(self.expr(e, env)), span: *span },
            Expr::Unsafe { body, span } => Expr::Unsafe { body: self.stmts(body, env), span: *span },
            Expr::If { cond, then_body, else_body, span } => Expr::If {
                cond: Box::new(self.expr(cond, env)),
                then_body: self.stmts(then_body, env),
                else_body: self.stmts(else_body, env),
                span: *span,
            },
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                let mut inner = env.clone();
                let pattern = Box::new(pattern.map_bindings(&mut |b| self.bind_name(b, *span, &mut inner)));
                Expr::IfLet { pattern, scrutinee: Box::new(self.expr(scrutinee, env)), then_body: self.stmts(then_body, &inner), else_body: self.stmts(else_body, env), span: *span }
            }
            Expr::Match { scrutinee, arms, span } => Expr::Match {
                scrutinee: Box::new(self.expr(scrutinee, env)),
                arms: self.arms(arms, env),
                span: *span,
            },
            Expr::ArrayLit { elements, span, repeat } => Expr::ArrayLit {
                elements: elements.iter().map(|e| self.expr(e, env)).collect(),
                span: *span,
                repeat: *repeat,
            },
            Expr::Closure { params, ret_type, effects, body, span } => {
                let mut clos_env = env.clone();
                let new_params: Vec<Param> = params
                    .iter()
                    .map(|p| Param { name: self.bind_name(&p.name, p.span, &mut clos_env), ..p.clone() })
                    .collect();
                Expr::Closure {
                    params: new_params,
                    ret_type: ret_type.clone(),
                    effects: effects.clone(),
                    body: self.stmts(body, &clos_env),
                    span: *span,
                }
            }
        }
    }
}

fn collect_stmt_names(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { name, value, .. } => {
                out.insert(name.clone());
                collect_expr_names(value, out);
            }
            Stmt::Assign { target, value, .. } => {
                collect_expr_names(target, out);
                collect_expr_names(value, out);
            }
            Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                collect_expr_names(cond, out);
                collect_stmt_names(then_body, out);
                collect_stmt_names(else_body, out);
            }
            Stmt::While { cond, body, .. } => {
                collect_expr_names(cond, out);
                collect_stmt_names(body, out);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                out.insert(var.clone());
                collect_expr_names(start, out);
                collect_expr_names(end, out);
                collect_stmt_names(body, out);
            }
            Stmt::ForEach { var, iter, body, .. } => {
                out.insert(var.clone());
                collect_expr_names(iter, out);
                collect_stmt_names(body, out);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                collect_expr_names(scrutinee, out);
                collect_arm_names(arms, out);
            }
            Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => collect_stmt_names(body, out),
            Stmt::Fiber(fiber) => {
                for arm in &fiber.arms {
                    out.extend(arm.binding.iter().cloned());
                    arm.args.iter().for_each(|arg| collect_expr_names(&arg.expr, out));
                    collect_stmt_names(&arm.body, out);
                }
            }
            Stmt::Return { value: Some(v), .. } => collect_expr_names(v, out),
            Stmt::Expr { expr, .. } => collect_expr_names(expr, out),
            Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }
}

fn collect_arm_names(arms: &[MatchArm], out: &mut BTreeSet<String>) {
    for arm in arms {
        out.extend(arm.pattern.bound_names());
        if let Some(g) = &arm.guard { collect_expr_names(g, out); }
        collect_stmt_names(&arm.body, out);
    }
}

fn collect_expr_names(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Var(n, _) => {
            out.insert(n.clone());
        }
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
        Expr::UnitWrap { expr: e, .. }
        | Expr::Cast { expr: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Try { expr: e, .. } => collect_expr_names(e, out),
        Expr::Unsafe { body, .. } => collect_stmt_names(body, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_names(lhs, out);
            collect_expr_names(rhs, out);
        }
        Expr::Call { callee, args, .. } => {
            out.insert(callee.clone());
            args.iter().for_each(|a| collect_expr_names(&a.expr, out));
        }
        Expr::MethodCall { receiver, args, .. } => {
            collect_expr_names(receiver, out);
            args.iter().for_each(|a| collect_expr_names(&a.expr, out));
        }
        Expr::CallExpr { callee, args, .. } => {
            collect_expr_names(callee, out);
            args.iter().for_each(|a| collect_expr_names(&a.expr, out));
        }
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            collect_expr_names(cond, out);
            collect_stmt_names(then_body, out);
            collect_stmt_names(else_body, out);
        }
        Expr::Match { scrutinee, arms, .. } => {
            collect_expr_names(scrutinee, out);
            collect_arm_names(arms, out);
        }
        Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| collect_expr_names(e, out)),
        Expr::Closure { params, body, .. } => {
            out.extend(params.iter().map(|p| p.name.clone()));
            collect_stmt_names(body, out);
        }
    }
}

/// Capture-avoiding substitution replacing every free `Expr::Var("self", _)` in `expr` with `rep`.
#[must_use]
pub(super) fn subst_self_impl(expr: &Expr, rep: &Expr) -> Expr {
    let mut ctx = SubstCtx::new(expr, rep);
    let mut env = BTreeMap::new();
    env.insert("self".to_string(), rep.clone());
    ctx.expr(expr, &env)
}

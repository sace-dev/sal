//! Capture analysis for closure literals: which enclosing locals a closure body mentions,
//! and the strongest way it uses each one.
//!
//! A name is captured when the body mentions it (as a variable, a callee or the root of an
//! argument / assignment place) without binding it first, and the enclosing function has it
//! in scope. The capture mode is the strongest use: `take` (moved into a `take` argument),
//! then `edit` (assigned, or passed as an `edit` argument), then `read`. Captures are
//! reported in order of first mention, so lifting is deterministic.

use sal_core::ast::{AstChild, CallArg, Expr, MatchArm, ParamMode, Stmt};
use std::collections::BTreeSet;

/// One captured enclosing local and the strongest mode the closure body uses it in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Use {
    pub(crate) name: String,
    pub(crate) mode: ParamMode,
}

/// Free-variable walk over one closure body.
struct Walk<'a> {
    /// True for a local of the enclosing function (the capturable names).
    outer: &'a dyn Fn(&str) -> bool,
    /// Names bound inside the closure, innermost scope last.
    bound: Vec<BTreeSet<String>>,
    uses: Vec<Use>,
}

/// The captures of a closure with parameters `params` and body `body`, where `outer` says
/// whether a name is a local of the enclosing function.
// @sace-calls stmts
pub(crate) fn captures(params: &[String], body: &[Stmt], outer: &dyn Fn(&str) -> bool) -> Vec<Use> {
    let mut walk = Walk { outer, bound: vec![params.iter().cloned().collect()], uses: Vec::new() };
    walk.stmts(body);
    walk.uses
}

impl Walk<'_> {
    fn is_bound(&self, name: &str) -> bool {
        self.bound.iter().any(|scope| scope.contains(name))
    }

    fn bind(&mut self, name: &str) {
        if let Some(scope) = self.bound.last_mut() {
            scope.insert(name.to_string());
        }
    }

    /// Records a use of `name` in `mode` (`ParamMode` orders `read < edit < take`).
    // @sace-calls is_bound
    fn note(&mut self, name: &str, mode: ParamMode) {
        if self.is_bound(name) || !(self.outer)(name) {
            return;
        }
        match self.uses.iter_mut().find(|u| u.name == name) {
            Some(found) => found.mode = found.mode.max(mode),
            None => self.uses.push(Use { name: name.to_string(), mode }),
        }
    }

    /// Statements in a fresh nested scope.
    // @sace-calls stmts
    fn block(&mut self, body: &[Stmt], binds: &[String]) {
        self.bound.push(binds.iter().cloned().collect());
        self.stmts(body);
        self.bound.pop();
    }

    // @sace-calls block
    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            let binds = arm.pattern.bound_names();
            self.block(&arm.body, &binds);
        }
    }

    // @sace-calls expr
    // @sace-calls note
    fn args(&mut self, args: &[CallArg]) {
        for arg in args {
            if arg.mode != ParamMode::Read
                && let Some(root) = arg.expr.root_var()
            {
                self.note(root, arg.mode);
            }
            self.expr(&arg.expr);
        }
    }

    // @sace-calls arms
    // @sace-calls bind
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls note
        // @sace-calls arms
    // @sace-calls bind
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls note
    fn stmts(&mut self, body: &[Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.expr(value);
                    self.bind(name);
                }
                Stmt::Assign { target, value, .. } => {
                    if let Some(root) = target.root_var() {
                        self.note(root, ParamMode::Edit);
                    }
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.block(body, std::slice::from_ref(var));
                }
                Stmt::ForEach { var, iter, body, .. } => {
                    self.expr(iter);
                    self.block(body, std::slice::from_ref(var));
                }
                Stmt::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
                    self.expr(scrutinee);
                    self.block(then_body, &pattern.bound_names());
                    self.block(else_body, &[]);
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                _ => stmt.visit_children(|child| match child {
                    AstChild::Expr(e) => self.expr(e),
                    AstChild::Block(b) => self.block(b, &[]),
                }),
            }
        }
    }

    // @sace-calls args
    // @sace-calls arms
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls note
        // @sace-calls args
    // @sace-calls arms
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls note
    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(name, _) => self.note(name, ParamMode::Read),
            Expr::Call { callee, args, .. } => {
                self.note(callee, ParamMode::Read);
                self.args(args);
            }
            Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
                self.expr(callee);
                self.args(args);
            }
            Expr::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
                self.expr(scrutinee);
                self.block(then_body, &pattern.bound_names());
                self.block(else_body, &[]);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::Closure { params, body, .. } => {
                let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                self.block(body, &names);
            }
            _ => e.visit_children(|child| match child {
                AstChild::Expr(c) => self.expr(c),
                AstChild::Block(b) => self.block(b, &[]),
            }),
        }
    }
}

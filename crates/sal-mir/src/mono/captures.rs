//! Capture analysis for closure literals: which enclosing locals a closure body mentions,
//! and the strongest way it uses each one.
//!
//! A name is captured when the body mentions it (as a variable, a callee or the root of an
//! argument / assignment place) without binding it first, and the enclosing function has it
//! in scope. The capture mode is the strongest use: `take` (moved into a `take` argument),
//! then `edit` (assigned, or passed as an `edit` argument), then `read`. Captures are
//! reported in order of first mention, so lifting is deterministic.

use sal_core::ast::{CallArg, Expr, MatchArm, ParamMode, Pattern, Stmt};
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
            let binds = match &arm.pattern {
                Pattern::Variant { bindings, .. } => bindings.clone(),
                _ => Vec::new(),
            };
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
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.expr(cond);
                    self.block(then_body, &[]);
                    self.block(else_body, &[]);
                }
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.block(body, &[]);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.block(body, std::slice::from_ref(var));
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => self.expr(e),
                Stmt::Defer { body, .. } => self.block(body, &[]),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls args
    // @sace-calls arms
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls note
    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(name, _) => self.note(name, ParamMode::Read),
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
            Expr::UnitWrap { expr, .. }
            | Expr::Cast { expr, .. }
            | Expr::Unary { expr, .. }
            | Expr::Old { expr, .. }
            | Expr::Try { expr, .. }
            | Expr::FieldAccess { base: expr, .. } => self.expr(expr),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::Call { callee, args, .. } => {
                self.note(callee, ParamMode::Read);
                self.args(args);
            }
            Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
                self.expr(callee);
                self.args(args);
            }
            Expr::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.block(then_body, &[]);
                self.block(else_body, &[]);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|x| self.expr(x)),
            Expr::Closure { params, body, .. } => {
                let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                self.block(body, &names);
            }
        }
    }
}

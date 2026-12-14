//! Capture analysis: the free variables of a closure body, split by how the body uses them.

use sal_core::ast::{CallArg, Param};
use sal_core::{Expr, Item, MatchArm, Module, ParamMode, Pattern, Stmt};
use std::collections::BTreeSet;

/// Free variables of a closure body, split by how the body uses them.
pub(super) struct CaptureWalk<'m> {
    module: &'m Module,
    bound: Vec<BTreeSet<String>>,
    pub(super) reads: BTreeSet<String>,
    pub(super) edits: BTreeSet<String>,
    pub(super) takes: BTreeSet<String>,
}

impl<'m> CaptureWalk<'m> {
    pub(super) fn new(module: &'m Module, params: &[Param]) -> Self {
        let bound = vec![params.iter().map(|param| param.name.clone()).collect()];
        Self { module, bound, reads: BTreeSet::new(), edits: BTreeSet::new(), takes: BTreeSet::new() }
    }

    fn note(&mut self, name: &str, mode: ParamMode) {
        if self.bound.iter().any(|scope| scope.contains(name)) {
            return;
        }
        let set = match mode {
            ParamMode::Read => &mut self.reads,
            ParamMode::Edit => &mut self.edits,
            ParamMode::Take => &mut self.takes,
        };
        set.insert(name.to_string());
    }

    fn scoped(&mut self, names: impl IntoIterator<Item = String>, body: &[Stmt]) {
        self.bound.push(names.into_iter().collect());
        self.stmts(body);
        self.bound.pop();
    }

    pub(super) fn stmts(&mut self, body: &[Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.expr(value);
                    if let Some(scope) = self.bound.last_mut() {
                        scope.insert(name.clone());
                    }
                }
                Stmt::Assign { target, value, .. } => {
                    self.place(target, ParamMode::Edit);
                    self.expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => self.branches(cond, then_body, else_body),
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.scoped([], body);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.scoped([var.clone()], body);
                }
                Stmt::Match { scrutinee, arms, .. } => self.arms(scrutinee, arms),
                Stmt::Return { value: Some(expr), .. } | Stmt::Expr { expr, .. } => self.expr(expr),
                Stmt::Defer { body, .. } => self.scoped([], body),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    fn branches(&mut self, cond: &Expr, then_body: &[Stmt], else_body: &[Stmt]) {
        self.expr(cond);
        self.scoped([], then_body);
        self.scoped([], else_body);
    }

    fn arms(&mut self, scrutinee: &Expr, arms: &[MatchArm]) {
        self.expr(scrutinee);
        for arm in arms {
            let names = match &arm.pattern {
                Pattern::Variant { bindings, .. } => bindings.clone(),
                _ => Vec::new(),
            };
            self.scoped(names, &arm.body);
        }
    }

    /// A written or moved place captures its root variable.
    fn place(&mut self, target: &Expr, mode: ParamMode) {
        let (base, path) = target.array_place();
        for step in path {
            if let sal_core::ast::ArrayProjection::Index(arg) = step {
                self.expr(&arg.expr);
            }
        }
        match base.root_var() {
            Some(root) => self.note(root, mode),
            None => self.expr(target),
        }
    }

    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
            Expr::Var(name, _) => self.note(name, ParamMode::Read),
            Expr::UnitWrap { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Unary { expr: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Try { expr: inner, .. }
            | Expr::FieldAccess { base: inner, .. } => self.expr(inner),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::Call { callee, args, .. } => {
                self.note(callee, ParamMode::Read);
                self.args(Some(callee), args);
            }
            Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
                self.expr(callee);
                self.args(None, args);
            }
            Expr::If { cond, then_body, else_body, .. } => self.branches(cond, then_body, else_body),
            Expr::Match { scrutinee, arms, .. } => self.arms(scrutinee, arms),
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|element| self.expr(element)),
            Expr::Closure { params, body, .. } => self.scoped(params.iter().map(|param| param.name.clone()), body),
        }
    }

    /// Arguments in `edit` / `take` position (written at the call, declared by a module
    /// function, or `arraySet`'s array) capture their place by that mode.
    fn args(&mut self, callee: Option<&str>, args: &[CallArg]) {
        let declared = callee.and_then(|name| {
            self.module.items.iter().find_map(|item| match item {
                Item::Fn(f) if f.sig.name == name => Some(f.sig.params.as_slice()),
                _ => None,
            })
        });
        for (i, arg) in args.iter().enumerate() {
            let mode = match declared.and_then(|params| params.get(i)) {
                _ if matches!(callee, Some("arraySet" | "sliceSet" | "asEditSlice" | "subSliceEdit")) && i == 0 => ParamMode::Edit,
                Some(param) if arg.mode == ParamMode::Read => param.mode,
                _ => arg.mode,
            };
            if mode == ParamMode::Read {
                self.expr(&arg.expr);
            } else {
                self.place(&arg.expr, mode);
            }
        }
    }
}

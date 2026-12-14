//! `let`-bound closure literals as statically known closures (Mode A for locals).
//!
//! `let f = function(...) ... end` binds `f` to its lifted closure instead of building a
//! defunctionalized value, so `f(args)` is a direct call of `__sal_closure_<n>` passing the
//! captures in their modes (an `edit` capture updates the caller's local in place, and a
//! `Slice` capture never becomes a `choice` payload field), and `f` passed to a higher-order
//! function specializes it. Any other use of `f` (returned, stored, passed dynamically) still
//! builds the first-class value, at that use.
//!
//! A static call reads its captures at the call, whereas a first-class closure copies its
//! `read` / `take` captures when it is created (mutable value semantics), and every `edit`
//! capture names the caller's local. So the binding is only made static when the rest of the
//! block cannot tell the difference: `f` is never mentioned where a captured local is shadowed
//! (lexically: a later `let` of the same block up to its end, or a parameter, loop variable or
//! pattern binding of a nested scope around the mention; the same name bound in a scope that
//! never mentions `f`, such as another closure's parameter, is harmless), no `read` / `take`
//! capture is assigned or passed by `edit` / `take` where it is not shadowed (assigning a
//! shadowing local leaves the captured one alone) or held by `edit` / `take` in another known
//! closure mentioned there (calling it mutates or moves the local), and a closure moving a
//! capture in is mentioned at most once. Otherwise the closure is a first-class value exactly
//! as before.

use super::MonoResult;
use super::captures::captures;
use super::expr::FnCx;
use sal_core::ast::{CallArg, Expr, MatchArm, ParamMode, Pattern, Stmt, TypeExpr};
use std::collections::BTreeSet;

/// What the statements after a `let f = <closure>` do, nested closures included.
struct Touched<'a> {
    /// The `let`-bound name.
    name: &'a str,
    /// Roots of places assigned or passed by `edit` / `take` where no binding after the
    /// closure shadows them (so the captured local itself).
    mutated: BTreeSet<String>,
    /// Names bound by `let`, `for`, a pattern or a closure parameter that are in scope at the
    /// current point of the walk (innermost last).
    scope: Vec<String>,
    /// Every name in `scope` at some mention of `name`: a static call there would pass the
    /// shadowing local instead of the captured one.
    shadowed: BTreeSet<String>,
    /// Mentions of `name`, as a value or a callee.
    mentions: usize,
    /// Every name mentioned as a value or a callee.
    named: BTreeSet<String>,
}

impl Touched<'_> {
    fn mention(&mut self, name: &str) {
        if name == self.name {
            self.mentions += 1;
            self.shadowed.extend(self.scope.iter().cloned());
        }
        self.named.insert(name.to_string());
    }

    /// Records that the place rooted at `root` is assigned or passed by `edit` / `take`, unless
    /// `root` names a binding made after the closure (in `scope`), not the captured local.
    fn mutate(&mut self, root: &str) {
        if !self.scope.iter().any(|n| n == root) {
            self.mutated.insert(root.to_string());
        }
    }

    /// `body` as a nested block in which `binds` (closure parameters, a loop variable or
    /// pattern bindings) are in scope; they and the block's own `let`s end with it.
    // @sace-calls stmts
    fn block(&mut self, binds: &[String], body: &[Stmt]) {
        let mark = self.scope.len();
        self.scope.extend(binds.iter().cloned());
        self.stmts(body);
        self.scope.truncate(mark);
    }

    // @sace-calls block
    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            let binds = match &arm.pattern {
                Pattern::Variant { bindings, .. } => bindings.as_slice(),
                Pattern::Wildcard | Pattern::Int(_) | Pattern::UInt128(_) | Pattern::Bool(_) => &[],
            };
            self.block(binds, &arm.body);
        }
    }

    // @sace-calls expr
    // @sace-calls mutate
    fn args(&mut self, args: &[CallArg]) {
        for arg in args {
            if arg.mode != ParamMode::Read
                && let Some(root) = arg.expr.root_var()
            {
                self.mutate(root);
            }
            self.expr(&arg.expr);
        }
    }

    /// The statements of the current block: a `let` shadows from the next statement on.
    // @sace-calls arms
    // @sace-calls block
    // @sace-calls expr
    // @sace-calls mutate
    fn stmts(&mut self, body: &[Stmt]) {
        for stmt in body {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.expr(value);
                    self.scope.push(name.clone());
                }
                Stmt::Assign { target, value, .. } => {
                    if let Some(root) = target.root_var() {
                        self.mutate(root);
                    }
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.expr(cond);
                    self.block(&[], then_body);
                    self.block(&[], else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.block(&[], body);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.block(std::slice::from_ref(var), body);
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => self.expr(e),
                Stmt::Defer { body, .. } => self.block(&[], body),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls args
    // @sace-calls arms
    // @sace-calls block
    // @sace-calls mention
    fn expr(&mut self, e: &Expr) {
        match e {
            Expr::Var(name, _) => self.mention(name),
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
                self.mention(callee);
                self.args(args);
            }
            Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
                self.expr(callee);
                self.args(args);
            }
            Expr::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.block(&[], then_body);
                self.block(&[], else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|x| self.expr(x)),
            Expr::Closure { params, body, .. } => {
                let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
                self.block(&names, body);
            }
        }
    }
}

impl FnCx<'_> {
    /// Binds `s = let f = <closure literal>` as a statically known closure when the statements
    /// after it in its block (`rest`, then `after`) allow it; `false` leaves `s` to be
    /// rewritten as an ordinary `let` of a first-class value.
    // @sace-calls bind_known
    // @sace-calls captures
    // @sace-calls known_bound
    // @sace-calls lift
    // @sace-calls local
    // @sace-calls stmts
    pub(crate) fn let_known(&mut self, s: &Stmt, rest: &[Stmt], after: &[Stmt]) -> MonoResult<bool> {
        let Stmt::Let { mutable: false, name, ty, value: Expr::Closure { params, ret_type, effects, body, span }, .. } = s else {
            return Ok(false);
        };
        if ty.as_ref().is_some_and(|t| !matches!(t, TypeExpr::Fn { .. })) {
            return Ok(false);
        }
        let mut touched =
            Touched { name, mutated: BTreeSet::new(), scope: Vec::new(), shadowed: BTreeSet::new(), mentions: 0, named: BTreeSet::new() };
        // `rest` and `after` are one block: a `let` in `rest` still shadows in `after`.
        touched.stmts(rest);
        touched.stmts(after);
        // @sace-calls local_binding
        let norm = |n: String| self.local_binding(&n).map_or(n, |(e, _)| e);
        let mut mutated: BTreeSet<String> = touched.mutated.into_iter().map(norm).collect();
        let shadowed: BTreeSet<String> = touched.shadowed.into_iter().map(norm).collect();
        for other in touched.named.iter().filter_map(|n| self.known_bound(n)) {
            let held = other.lifted.captures.iter().zip(other.args);
            mutated.extend(held.filter(|(c, _)| c.mode != ParamMode::Read).map(|(_, a)| a));
        }
        let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let mut held: Vec<(String, ParamMode)> = Vec::new();
        for u in captures(&names, body, &|n| self.local(n).is_some() || self.known_bound(n).is_some()) {
            match self.known_bound(&u.name) {
                Some(bound) => held.extend(bound.lifted.captures.iter().zip(bound.args).map(|(c, a)| (a, c.mode))),
                None => {
                    let (emitted, ty) = self.local_binding(&u.name).ok_or_else(|| self.err(format!("unknown capture `{}`", u.name)))?;
                    let must = self.m.table.is_must_type(&ty);
                    held.push((emitted, if must { ParamMode::Take } else { u.mode }));
                }
            }
        }
        let stable = held
            .iter()
            .all(|(local, mode)| !shadowed.contains(local) && (*mode == ParamMode::Edit || !mutated.contains(local)));
        let moves = held.iter().any(|(_, mode)| *mode == ParamMode::Take);
        if !stable || (moves && touched.mentions > 1) {
            return Ok(false);
        }
        let bound = self.lift(params, ret_type, effects, body, *span)?;
        self.bind_known(name, bound);
        Ok(true)
    }
}

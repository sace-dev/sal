//! Scope-aware symbol references for SAL items, closures included.
//!
//! `sal_core::extract_refs` classifies references but has no notion of scope. This module
//! walks function and test bodies itself, so a type, call, constructor, unit or variant
//! named anywhere (closure parameter types, return types and bodies included) emits an edge,
//! while a call through a local function value never does. As in `sal_core`'s checker
//! (`check_call`), a local of function type (an `Fn` / `FnOnce`-typed parameter or closure
//! parameter, or a `let` / `var` annotated `Fn` or initialised with a function value: a
//! closure literal, another local function value, or a call to a top-level function declared
//! to return `Fn` / `FnOnce`) shadows every
//! top-level declaration of the same callee name until a later binding of that name or the
//! end of its block. Any other local (`x: Int`, `for i`, `case Some(v)`) leaves `x(...)`
//! naming the top-level `x`. The token-level rename scanner in `rename::closure` applies the
//! identical rule. Each leaf reference is still classified by `extract_refs`, so built-in
//! types, built-in variants and constructor-versus-call kinds stay identical to `sal_core`.

use sal_core::{
    ContractClause, EffectSet, Expr, Item, MatchArm, Param, Span, Stmt, SymbolRef, TestDecl,
    TypeExpr, extract_refs,
};
use std::collections::BTreeSet;

/// Every outgoing reference of `item`: its signature's references from `extract_refs` plus
/// a scoped walk of its contracts and body, where calls through local function values are
/// never references. Without module context no call is known to return a function value, so
/// `let f = makeAdder(1)` never shadows `f` (a conservative superset of `symbol_refs_with`).
// @sace-calls symbol_refs_with
#[must_use]
pub fn symbol_refs(item: &Item) -> BTreeSet<SymbolRef> {
    symbol_refs_with(item, &|_| false)
}

/// True when `item` is a function declared to return a function value (`returns Fn(...)`).
pub(crate) fn returns_fn_value(item: &Item) -> bool {
    match item {
        Item::Fn(decl) => matches!(decl.sig.ret, TypeExpr::Fn { .. }),
        Item::ExternFn(sig) => matches!(sig.ret, TypeExpr::Fn { .. }),
        Item::Unit(_) | Item::TypeAlias(_) | Item::Record(_) | Item::Choice(_) | Item::Flags(_) | Item::Test(_) | Item::Law(_) | Item::Use(_) | Item::Global(_) | Item::Const(_) => false,
    }
}

/// `symbol_refs` where `returns_fn(callee)` tells whether a top-level callee name (as written
/// in `item`) denotes a function declared to return `Fn` / `FnOnce`, so a local initialised
/// by calling it is a function value.
// @sace-calls binder
pub(crate) fn symbol_refs_with(item: &Item, returns_fn: &dyn Fn(&str) -> bool) -> BTreeSet<SymbolRef> {
    let mut walker = ScopedWalker { scopes: Vec::new(), found: BTreeSet::new(), returns_fn };
    let mut refs = match item {
        Item::Fn(decl) => {
            walker.scopes.push(Vec::new());
            for p in &decl.sig.params {
                if let Some(default) = &p.default {
                    walker.expr(default);
                }
                walker.bind(binder(&p.name, &p.ty));
            }
            for clause in &decl.contracts {
                match clause {
                    ContractClause::Requires(e, _)
                    | ContractClause::Ensures(e, _)
                    | ContractClause::Decreases(e, _) => walker.expr(e),
                }
            }
            walker.scoped(Vec::new(), &decl.body);
            for ov in &decl.target_overrides {
                walker.scoped(Vec::new(), &ov.body);
            }
            extract_refs(&Item::ExternFn(decl.sig.clone()))
        }
        Item::Test(test) => {
            walker.scopes.push(Vec::new());
            walker.stmts(&test.body);
            BTreeSet::new()
        }
        Item::Law(law) => {
            walker.scopes.push(law.params.iter().map(|p| binder(&p.name, &p.ty)).collect());
            walker.stmts(&law.as_check_fn().body);
            BTreeSet::new()
        }
        Item::TypeAlias(t) => {
            if let Some(pred) = &t.predicate {
                walker.scopes.push(vec![("self".to_string(), false)]);
                walker.expr(pred);
                walker.scopes.pop();
            }
            extract_refs(item)
        }
        Item::Record(rec) => {
            if !rec.invariants.is_empty() {
                walker.scopes.push(vec![("self".to_string(), false)]);
                for (inv, _) in &rec.invariants {
                    walker.expr(inv);
                }
                walker.scopes.pop();
            }
            extract_refs(item)
        }
        Item::Global(g) => {
            walker.scopes.push(Vec::new());
            walker.expr(&g.value);
            walker.scopes.pop();
            extract_refs(item)
        }
        Item::Const(c) => {
            walker.scopes.push(Vec::new());
            walker.expr(&c.value);
            walker.scopes.pop();
            extract_refs(item)
        }
        Item::Flags(f) => {
            walker.scopes.push(Vec::new());
            for m in &f.members {
                walker.expr(&m.value);
            }
            walker.scopes.pop();
            extract_refs(item)
        }
        Item::ExternFn(sig) => {
            walker.scopes.push(Vec::new());
            for p in &sig.params {
                if let Some(default) = &p.default {
                    walker.expr(default);
                }
            }
            walker.scopes.pop();
            extract_refs(item)
        }
        Item::Unit(_) | Item::Choice(_) | Item::Use(_) => {
            extract_refs(item)
        }
    };
    // Calling the enclosing function (directly or from a closure) is recursion, never an edge.
    refs.extend(walker.found.into_iter().filter(|r| r.name != item.name()));
    refs
}

/// A local binding: its name and whether it holds a function value (shadows callees).
type Binder = (String, bool);

/// A parameter binder for `name` of type `ty`: callable when the type is `Fn` / `FnOnce`.
fn binder(name: &str, ty: &TypeExpr) -> Binder {
    (name.to_string(), matches!(ty, TypeExpr::Fn { .. }))
}

/// Walks a function or test body, tracking the local bindings of every enclosing block.
struct ScopedWalker<'a> {
    /// Block scopes, innermost last; the outermost holds the function's parameters.
    scopes: Vec<Vec<Binder>>,
    found: BTreeSet<SymbolRef>,
    /// Whether a top-level callee name denotes a function declared to return `Fn` / `FnOnce`.
    returns_fn: &'a dyn Fn(&str) -> bool,
}

impl ScopedWalker<'_> {
    /// True when the innermost binding named `name` is a local function value.
    fn calls_local(&self, name: &str) -> bool {
        self.scopes
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev())
            .find(|(bound, _)| bound == name)
            .is_some_and(|(_, callable)| *callable)
    }

    /// True when an untyped binder initialised with `value` holds a function value: a closure
    /// literal, a local function value (`let add = cb`) or a call to a top-level function
    /// declared to return one (`let add = makeAdder(1)`).
    // @sace-calls calls_local
    fn fn_value(&self, value: &Expr) -> bool {
        match value {
            Expr::Closure { .. } | Expr::GenericValue { .. } => true,
            Expr::Var(name, _) => self.calls_local(name),
            Expr::Call { callee, .. } => !self.calls_local(callee) && (self.returns_fn)(callee),
            _ => false,
        }
    }

    fn bind(&mut self, local: Binder) {
        if let Some(frame) = self.scopes.last_mut() {
            frame.push(local);
        }
    }

    /// Classifies one leaf statement (children already stripped) with `extract_refs`.
    fn leaf(&mut self, stmt: Stmt) {
        let probe = Item::Test(TestDecl {
            name: String::new(),
            effects: EffectSet::default(),
            body: vec![stmt],
            namespace: Vec::new(),
            span: Span::default(),
        });
        self.found.extend(extract_refs(&probe));
    }

    // @sace-calls leaf
    fn ty(&mut self, ty: &TypeExpr) {
        let span = Span::default();
        let value = Expr::IntLit(0, span);
        self.leaf(Stmt::Let { mutable: false, is_take: false, name: String::new(), ty: Some(ty.clone()), value, span });
    }

    /// Walks `body` in its own block scope, which starts with `locals`.
    fn scoped(&mut self, locals: Vec<Binder>, body: &[Stmt]) {
        self.scopes.push(locals);
        self.stmts(body);
        self.scopes.pop();
    }

    // @sace-calls ty
    // @sace-calls binder
    fn closure(&mut self, params: &[Param], ret_type: &TypeExpr, body: &[Stmt]) {
        for param in params {
            self.ty(&param.ty);
            if let Some(default) = &param.default {
                self.expr(default);
            }
        }
        self.ty(ret_type);
        let locals = params.iter().map(|p| binder(&p.name, &p.ty)).collect();
        self.scoped(locals, body);
    }

    // @sace-calls scoped
    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            let span = arm.span;
            let probe = MatchArm { pattern: arm.pattern.clone(), guard: None, body: Vec::new(), span };
            self.leaf(Stmt::Match { scrutinee: Expr::IntLit(0, span), arms: vec![probe], span });
            let locals: Vec<Binder> = arm.pattern.bound_names().into_iter().map(|b| (b, false)).collect();
            self.scopes.push(locals);
            if let Some(guard) = &arm.guard {
                self.expr(guard);
            }
            self.stmts(&arm.body);
            self.scopes.pop();
        }
    }

    fn stmts(&mut self, body: &[Stmt]) {
        for stmt in body {
            self.stmt(stmt);
        }
    }

    // @sace-calls bind
    // @sace-calls fn_value
    fn stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                if let Some(ty) = ty {
                    self.ty(ty);
                }
                self.expr(value);
                let callable = ty.as_ref().map_or_else(|| self.fn_value(value), |ty| matches!(ty, TypeExpr::Fn { .. }));
                self.bind((name.clone(), callable));
            }
            Stmt::Assign { target, value, .. } => {
                self.expr(target);
                self.expr(value);
            }
            Stmt::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.scoped(Vec::new(), then_body);
                self.scoped(Vec::new(), else_body);
            }
            Stmt::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                self.expr(scrutinee);
                let probe = MatchArm { pattern: pattern.clone(), guard: None, body: Vec::new(), span: *span };
                self.leaf(Stmt::Match { scrutinee: Expr::IntLit(0, *span), arms: vec![probe], span: *span });
                let locals: Vec<Binder> = pattern.bound_names().into_iter().map(|b| (b, false)).collect();
                self.scoped(locals, then_body);
                self.scoped(Vec::new(), else_body);
            }
            Stmt::While { cond, body, .. } => {
                self.expr(cond);
                self.scoped(Vec::new(), body);
            }
            Stmt::ForRange { var, start, end, body, .. } => {
                self.expr(start);
                self.expr(end);
                self.scoped(vec![(var.clone(), false)], body);
            }
            Stmt::ForEach { var, iter, body, .. } => {
                self.expr(iter);
                self.scoped(vec![(var.clone(), false)], body);
            }
            Stmt::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Stmt::Return { value, .. } => {
                if let Some(value) = value {
                    self.expr(value);
                }
            }
            Stmt::Expr { expr, .. } => self.expr(expr),
            Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => self.scoped(Vec::new(), body),
            Stmt::Fiber(fiber) => {
                for arm in &fiber.arms {
                    arm.args.iter().for_each(|arg| self.expr(&arg.expr));
                    self.scoped(arm.binding.iter().map(|name| (name.clone(), false)).collect(), &arm.body);
                }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }

    // @sace-calls calls_local
    // @sace-calls closure
    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
            // Only variants are value references (`variant_ref`); locals are lowercase.
            Expr::Var(name, span) => self.leaf(Stmt::Expr { expr: Expr::Var(name.clone(), *span), span: *span }),
            Expr::GenericValue { name, type_args, span } => {
                type_args.iter().for_each(|ty| self.ty(ty));
                if !self.calls_local(name) {
                    let probe = Expr::Call { callee: name.clone(), args: Vec::new(), span: *span, type_args: Vec::new() };
                    self.leaf(Stmt::Expr { expr: probe, span: *span });
                }
            }
            Expr::UnitWrap { expr, unit, span } => {
                self.expr(expr);
                let probe = Expr::UnitWrap { expr: Box::new(Expr::IntLit(0, *span)), unit: unit.clone(), span: *span };
                self.leaf(Stmt::Expr { expr: probe, span: *span });
            }
            Expr::Cast { expr, ty, .. } => {
                self.expr(expr);
                self.ty(ty);
            }
            Expr::Unary { expr, .. } | Expr::Old { expr, .. } | Expr::Try { expr, .. } => self.expr(expr),
            Expr::FieldAccess { base, .. } => self.expr(base),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::ChainedCmp { operands, .. } => {
                operands.iter().for_each(|e| self.expr(e));
            }
            Expr::Call { callee, args, span, type_args } => {
                type_args.iter().for_each(|ty| self.ty(ty));
                if !self.calls_local(callee) {
                    let probe = Expr::Call { callee: callee.clone(), args: Vec::new(), span: *span, type_args: Vec::new() };
                    self.leaf(Stmt::Expr { expr: probe, span: *span });
                }
                args.iter().for_each(|arg| self.expr(&arg.expr));
            }
            Expr::MethodCall { receiver, method, args, span } => {
                self.expr(receiver);
                let probe = Expr::Call { callee: method.clone(), args: Vec::new(), span: *span, type_args: Vec::new() };
                self.leaf(Stmt::Expr { expr: probe, span: *span });
                args.iter().for_each(|arg| self.expr(&arg.expr));
            }
            Expr::CallExpr { callee: receiver, args, .. } => {
                self.expr(receiver);
                args.iter().for_each(|arg| self.expr(&arg.expr));
            }
            Expr::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.scoped(Vec::new(), then_body);
                self.scoped(Vec::new(), else_body);
            }
            Expr::IfLet { pattern, scrutinee, then_body, else_body, span } => {
                self.expr(scrutinee);
                let probe = MatchArm { pattern: (**pattern).clone(), guard: None, body: Vec::new(), span: *span };
                self.leaf(Stmt::Match { scrutinee: Expr::IntLit(0, *span), arms: vec![probe], span: *span });
                let locals: Vec<Binder> = pattern.bound_names().into_iter().map(|b| (b, false)).collect();
                self.scoped(locals, then_body);
                self.scoped(Vec::new(), else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| self.expr(e)),
            Expr::Closure { params, ret_type, body, .. } => self.closure(params, ret_type, body),
            Expr::Unsafe { body, .. } => self.scoped(Vec::new(), body),
        }
    }
}

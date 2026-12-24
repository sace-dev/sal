//! `Secret<T>` capture taint of closure bodies.
//!
//! A closure body is scanned from the names that hold secrets on entry: parameters and
//! captures whose type contains `Secret<T>`. Taint follows `let`, assignment and `match`
//! bindings, and a shadowing `let`, loop variable or untainted pattern binding clears it for
//! the rest of its block. A secret leaks when it reaches
//! - the closure's non-secret result;
//! - a sink call: a declared, built-in, local `Fn`, `CallExpr`, interface-method or record
//!   `Fn`-field callee (`h.cb(x)`, `(h.cb)(x)`) with an `io` / `log` / `net` / `ffi` / `hw`
//!   effect;
//! - an outer non-secret binding the closure captures by `edit`, assigned directly or passed
//!   `edit` to a call that also receives the secret (`out = extract(s)`).
//!
//! Nested closures have their own checker, which seeds from their `Secret`-typed captures.
//! Only flow-derived tainted names (no `Secret` type of their own) are carried into a nested
//! scan, minus the nested parameters that shadow them. Each leak is reported once.

use super::exprs::collect_expr_root_vars;
use super::{FnChecker, SymbolTable, builtin_fn_sig};
use crate::builtins::effects::SECRET_SINK_EFFECTS;
use crate::ast::{AstChild, CallArg, EffectSet, Expr, FnParamType, Param, ParamMode, Pattern, Span, Stmt, TypeExpr, qualify};
use std::collections::{BTreeMap, BTreeSet};

/// First name in `tainted` that `expr` mentions.
// @sace-calls collect_expr_root_vars
fn tainted_root(expr: &Expr, tainted: &BTreeSet<String>) -> Option<String> {
    let mut roots = BTreeSet::new();
    collect_expr_root_vars(expr, &mut roots);
    roots.into_iter().find(|r| tainted.contains(r))
}

/// The function type a closure literal evaluates to (its `once` flag is irrelevant here).
fn closure_type(params: &[Param], ret: &TypeExpr, effects: &EffectSet) -> TypeExpr {
    let params = params.iter().map(|p| FnParamType { mode: p.mode, ty: p.ty.clone() }).collect();
    TypeExpr::Fn { params, ret: Box::new(ret.clone()), effects: Box::new(effects.clone()), once: false }
}

/// What the scan knows at one point of a closure body.
#[derive(Debug, Clone, Default)]
struct Scope {
    /// Names holding (or derived from) a secret.
    names: BTreeSet<String>,
    /// Tainted names whose own type is `Secret`-carrying (a nested checker sees those).
    typed: BTreeSet<String>,
    /// Outer non-secret bindings captured by `edit`.
    edit_sinks: BTreeSet<String>,
    /// Known types of names in scope (callee and receiver lookups).
    types: BTreeMap<String, TypeExpr>,
}

/// `Secret<T>` flow through one closure body: the scope and the leaks found.
struct Taint<'t> {
    table: &'t SymbolTable,
    /// Namespace of the checked function: callees shadowed by a local stay unqualified.
    namespace: &'t [String],
    scope: Scope,
    leaks: Vec<(Span, String)>,
}

impl Taint<'_> {
    /// Binds `name` for the rest of the current block, shadowing any outer meaning.
    fn bind(&mut self, name: &str, tainted: bool, ty: Option<TypeExpr>) {
        let scope = &mut self.scope;
        scope.typed.remove(name);
        scope.edit_sinks.remove(name);
        if tainted {
            scope.names.insert(name.to_string());
        } else {
            scope.names.remove(name);
        }
        match ty {
            Some(ty) => {
                if tainted && self.table.contains_secret(&ty) {
                    scope.typed.insert(name.to_string());
                }
                scope.types.insert(name.to_string(), ty);
            }
            None => {
                scope.types.remove(name);
            }
        }
    }

    /// A nested block with `binds` bound on entry: its bindings die with it, while taint it
    /// adds to names of the enclosing blocks survives.
    // @sace-calls bind
    // @sace-calls stmts
    fn block(&mut self, ret: &TypeExpr, binds: &[String], tainted: bool, stmts: &[Stmt]) {
        let saved = self.scope.clone();
        for name in binds {
            self.bind(name, tainted, None);
        }
        self.stmts(ret, stmts);
        let names = std::mem::take(&mut self.scope.names);
        self.scope = Scope { names: names.union(&saved.names).cloned().collect(), ..saved };
    }

    // @sace-calls stmt_parts
    // @sace-calls expr
    // @sace-calls block
    // @sace-calls bind
    // @sace-calls leaked
    // @sace-calls closure_type
        // @sace-calls expr
    // @sace-calls block
    // @sace-calls bind
    // @sace-calls leaked
    // @sace-calls closure_type
    fn stmts(&mut self, ret: &TypeExpr, stmts: &[Stmt]) {
        for stmt in stmts {
            stmt.visit_children(|child| {
                if let AstChild::Expr(e) = child {
                    self.expr(ret, e);
                }
            });
            match stmt {
                Stmt::Let { name, ty, value, .. } => {
                    let declared = ty.as_ref().is_some_and(|t| self.table.contains_secret(t));
                    let tainted = declared || self.leaked(value).is_some();
                    let ty = ty.clone().or_else(|| match value {
                        Expr::Closure { params, ret_type, effects, .. } => Some(closure_type(params, ret_type, effects)),
                        _ => None,
                    });
                    self.bind(name, tainted, ty);
                }
                Stmt::Assign { target, value, span } => {
                    if let (Some(root), Some(secret)) = (target.root_var(), self.leaked(value)) {
                        if self.scope.edit_sinks.contains(root) {
                            self.leaks.push((*span, format!("information-flow violation: closure writes secret `{secret}` into captured outer binding `{root}`; it must stay wrapped in `Secret<T>`")));
                        }
                        // Written secret data may sit in any field now: taint the whole binding.
                        self.scope.names.insert(root.to_string());
                        self.scope.typed.remove(root);
                    }
                }
                Stmt::ForRange { var, body, .. } => self.block(ret, std::slice::from_ref(var), false, body),
                Stmt::ForEach { var, iter, body, .. } => {
                    let tainted = self.leaked(iter).is_some();
                    self.block(ret, std::slice::from_ref(var), tainted, body);
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    let tainted = self.leaked(scrutinee).is_some();
                    for arm in arms {
                        let binds = match &arm.pattern {
                            Pattern::Variant { bindings, .. } => bindings.clone(),
                            Pattern::Wildcard | Pattern::Int(_) | Pattern::UInt128(_) | Pattern::Bool(_) => Vec::new(),
                        };
                        self.block(ret, &binds, tainted, &arm.body);
                    }
                }
                Stmt::Return { value: Some(value), span } => {
                    if let Some(name) = self.leaked(value)
                        && !self.table.contains_secret(ret)
                    {
                        self.leaks.push((*span, format!("closure exposes secret `{name}` through its `{ret}` result; it must stay wrapped in `Secret<T>`")));
                    }
                }
                Stmt::Fiber(fiber) => fiber.arms.iter().for_each(|arm| self.block(ret, arm.binding.as_slice(), false, &arm.body)),
                _ => stmt.visit_children(|child| {
                    if let AstChild::Block(b) = child {
                        self.block(ret, &[], false, b);
                    }
                }),
            }
        }
    }

        /// The first tainted name whose secret `expr` reads. Field-sensitive for a name tainted only
    /// by its own `Secret`-carrying type (P2-17b): a field path whose type carries no secret
    /// (`a.id` of `record Acct { id: Int, key: Secret<Int> }`) reads nothing secret, and neither
    /// does a call that only receives such fields. Block-shaped expressions stay conservative.
    // @sace-calls tainted_root
    // @sace-calls place_type
    fn leaked(&self, expr: &Expr) -> Option<String> {
        let names = &self.scope.names;
        match expr {
            Expr::FieldAccess { .. } => {
                let root = expr.root_var().filter(|r| self.scope.typed.contains(*r));
                match root.and_then(|_| self.place_type(expr)) {
                    Some(ty) if !self.table.contains_secret(&ty) => None,
                    _ => tainted_root(expr, names),
                }
            }
            Expr::Var(..) | Expr::If { .. } | Expr::Match { .. } | Expr::Closure { .. } => tainted_root(expr, names),
            _ => {
                let mut found = None;
                expr.visit_children(|child| {
                    if found.is_none() && let AstChild::Expr(e) = child {
                        found = self.leaked(e);
                    }
                });
                found
            }
        }
    }

    /// Known type of a name or field path in the scanned scope (`h`, `h.inner.cb`).
    // @sace-calls record_instance
    fn place_type(&self, expr: &Expr) -> Option<TypeExpr> {
        match expr {
            Expr::Var(name, _) => self.scope.types.get(name).cloned(),
            Expr::FieldAccess { base, field, .. } => {
                let (_, fields) = self.table.record_instance(&self.place_type(base)?)?;
                fields.into_iter().find(|f| f.name == *field).map(|f| f.ty)
            }
            _ => None,
        }
    }

    /// Effects of the callee of a `CallExpr` (a closure literal or a function-valued name or
    /// field path, `(h.cb)(x)`) or of a method call (an interface method or a record's `Fn`
    /// field, `h.cb(x)`).
    // @sace-calls place_type
    // @sace-calls record_instance
    fn callee_effects(&self, expr: &Expr) -> Option<EffectSet> {
        let fn_effects = |ty: &TypeExpr| match ty {
            TypeExpr::Fn { effects, .. } => Some(effects.as_ref().clone()),
            _ => None,
        };
        match expr {
            Expr::CallExpr { callee, .. } => match callee.as_ref() {
                Expr::Closure { effects, .. } => Some(effects.as_ref().clone()),
                place => self.place_type(place).as_ref().and_then(fn_effects),
            },
            Expr::MethodCall { receiver, method, .. } => {
                let recv = self.place_type(receiver)?;
                if let TypeExpr::Named(iface) = &recv
                    && let Some(decl) = self.table.interfaces.get(iface)
                {
                    return decl.methods.iter().find(|m| m.name == *method).map(|m| m.effects.clone());
                }
                if let Some((_, fields)) = self.table.record_instance(&recv)
                    && let Some(eff) = fields.iter().find(|f| f.name == *method).and_then(|f| fn_effects(&f.ty))
                {
                    return Some(eff);
                }
                // @sace-calls method_effects
                super::methods::method_effects(self.table, &recv, method, self.namespace)
            }
            _ => None,
        }
    }

    /// One call: a secret argument of a sink, or a secret passed alongside an `edit` outer
    /// binding, leaks (at most one report per call).
    // @sace-calls leaked
    fn call(&mut self, label: &str, effects: Option<EffectSet>, args: &[CallArg], span: Span) {
        if let Some(effects) = effects.filter(|e| e.contains_any(&SECRET_SINK_EFFECTS))
            && let Some(name) = args.iter().find_map(|a| self.leaked(&a.expr))
        {
            self.leaks.push((span, format!("information-flow violation: closure passes secret `{name}` into sink `{label}` with effects {effects}")));
            return;
        }
        let secret = args.iter().filter(|a| a.mode != ParamMode::Edit).find_map(|a| self.leaked(&a.expr));
        let sinks = &self.scope.edit_sinks;
        let out = args.iter().filter(|a| a.mode == ParamMode::Edit).find_map(|a| a.expr.root_var().filter(|r| sinks.contains(*r)));
        if let (Some(name), Some(out)) = (secret, out) {
            self.leaks.push((span, format!("information-flow violation: closure passes secret `{name}` to `{label}` together with captured outer binding `{out}` by `edit`")));
        }
    }

    /// A nested closure literal: carry only flow-derived taint it does not shadow.
    // @sace-calls stmts
    fn nested(&mut self, params: &[Param], ret: &TypeExpr, body: &[Stmt]) {
        let shadowed: BTreeSet<&String> = params.iter().map(|p| &p.name).collect();
        let carried: BTreeSet<String> =
            self.scope.names.difference(&self.scope.typed).filter(|n| !shadowed.contains(n)).cloned().collect();
        if carried.is_empty() {
            return;
        }
        let mut types = self.scope.types.clone();
        types.extend(params.iter().map(|p| (p.name.clone(), p.ty.clone())));
        let scope = Scope { names: carried, types, ..Scope::default() };
        let mut inner = Taint { table: self.table, namespace: self.namespace, scope, leaks: Vec::new() };
        inner.stmts(ret, body);
        self.leaks.extend(inner.leaks);
    }

    // @sace-calls builtin_fn_sig
    // @sace-calls qualify
    // @sace-calls callee_effects
    // @sace-calls call
    // @sace-calls nested
    // @sace-calls expr_parts
        // @sace-calls builtin_fn_sig
    // @sace-calls qualify
    // @sace-calls callee_effects
    // @sace-calls method_receiver_mode
    // @sace-calls call
    // @sace-calls nested
    fn expr(&mut self, ret: &TypeExpr, expr: &Expr) {
        match expr {
            Expr::Closure { params, ret_type, body, .. } => return self.nested(params, ret_type, body),
            Expr::Call { callee, args, span, .. } => {
                let effects = match self.scope.types.get(callee) {
                    Some(TypeExpr::Fn { effects, .. }) => Some(effects.as_ref().clone()),
                    _ => {
                        let declared = self.table.functions.get(callee).or_else(|| self.table.functions.get(&qualify(self.namespace, callee)));
                        declared.cloned().or_else(|| builtin_fn_sig(callee)).map(|s| s.effects)
                    }
                };
                self.call(callee, effects, args, *span);
            }
            Expr::CallExpr { args, span, .. } => self.call("closure value", self.callee_effects(expr), args, *span),
            Expr::MethodCall { receiver, method, args, span } => {
                let recv_mode = self
                    .place_type(receiver)
                    .map_or(ParamMode::Read, |ty| super::methods::method_receiver_mode(self.table, &ty, method, self.namespace));
                let mut all_args = Vec::with_capacity(args.len() + 1);
                all_args.push(CallArg { mode: recv_mode, name: None, expr: (**receiver).clone(), span: receiver.span() });
                all_args.extend(args.iter().cloned());
                self.call(method, self.callee_effects(expr), &all_args, *span);
            }
            _ => {}
        }
        expr.visit_children(|child| match child {
            AstChild::Expr(e) => self.expr(ret, e),
            AstChild::Block(b) => self.block(ret, &[], false, b),
        });
    }
}

impl FnChecker<'_> {
    /// `Secret<T>` capture taint of one closure literal.
    // @sace-calls captures_of
    // @sace-calls stmts
    pub(super) fn check_closure_secrets(&mut self, params: &[Param], ret: &TypeExpr, body: &[Stmt]) {
        let table = self.table;
        let mut scope = Scope::default();
        for p in params {
            if table.contains_secret(&p.ty) {
                scope.names.insert(p.name.clone());
                scope.typed.insert(p.name.clone());
            }
            scope.types.insert(p.name.clone(), p.ty.clone());
        }
        for (name, mode) in self.captures_of(params, body) {
            let Some(b) = self.locals.get(&name) else { continue };
            if table.contains_secret(&b.ty) {
                scope.names.insert(name.clone());
                scope.typed.insert(name.clone());
            } else if mode == ParamMode::Edit {
                scope.edit_sinks.insert(name.clone());
            }
            scope.types.insert(name, b.ty.clone());
        }
        if scope.names.is_empty() {
            return;
        }
        let mut taint = Taint { table, namespace: &self.sig.namespace, scope, leaks: Vec::new() };
        taint.stmts(ret, body);
        for (span, message) in taint.leaks {
            let reported = self.diags.iter().any(|d| d.line == span.line && d.col == span.col && d.message == message);
            if !reported {
                self.push(span, message, Some(super::hints::secret_sink_hint()));
            }
        }
    }
}

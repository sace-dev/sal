//! Closure rules: capture inference, escape safety and higher-order effect / `may_suspend`
//! polymorphism (`Secret<T>` capture taint lives in `closure_taint`).
//!
//! Capture modes are the ones `closures` types a closure with (`ClosuresModel.lean`). An
//! *escaping* closure (returned, stored into a record / choice / container / array, moved
//! into a callee with `take`, or assigned to a place that outlives the current block) must
//! not hold an `edit` borrow of outer storage or a borrowed `Slice<T>` / `StrSlice` view:
//! both would dangle. A non-escaping closure (bound locally or passed straight to a call)
//! may capture anything with zero heap allocation; while it is in scope it borrows its
//! `edit` and view captures exactly like a local slice does, so they are not mutated under
//! it. A borrowed (non-`take`) function parameter may be such a closure of the caller, so it
//! never escapes either: a callee that keeps a callback receives it with `take`.
//!
//! Effects follow `SuspendPoly.lean`: a higher-order function is checked once against its
//! declared callback types, and each call `ho(cb)` is charged `sig(ho) ∪ sig(cb)` at the call
//! site (`fn_types::check_arg_assignable`, for every call form).

use super::closures::syntactic_captures;
use super::fn_types::{erased_closure_type, holds_family};
use super::slices::SliceBorrow;
use super::generic_calls::poly_builtin_sig;
use super::{FnChecker, LocalBinding, SymbolTable, builtin_fn_sig};
use crate::ast::{CallArg, EffectSet, Expr, FnParamType, Param, ParamMode, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// Nested record / choice expansions `holds_fn` follows along one path before assuming a
/// function inside (only an ever-growing polymorphic recursion gets that deep).
pub(super) const MAX_FN_HOLDER_DEPTH: usize = 64;

/// `ty` is or contains a function type (`Fn() returns Int`, `Option<Fn() returns Int>`, a
/// record or choice with a function-typed field): a value of it may hold a closure and
/// whatever storage that closure borrows.
// @sace-calls holds_fn_in
pub(super) fn holds_fn(table: &SymbolTable, ty: &TypeExpr) -> bool {
    holds_fn_in(table, ty, &mut BTreeSet::new(), 0)
}

/// `holds_fn` expanding each record / choice instantiation once (`seen` guards cycles) at
/// nesting `depth`; an ever-growing polymorphic recursion is taken to hold a function.
// @sace-calls record_instance
// @sace-calls choice_instance
fn holds_fn_in(table: &SymbolTable, ty: &TypeExpr, seen: &mut BTreeSet<String>, depth: usize) -> bool {
    match ty {
        TypeExpr::Fn { .. } => return true,
        TypeExpr::Array { elem, .. } => return holds_fn_in(table, elem, seen, depth),
        TypeExpr::Generic { args, .. } if args.iter().any(|a| holds_fn_in(table, a, seen, depth)) => return true,
        TypeExpr::Generic { .. } | TypeExpr::Named(_) => {}
    }
    if !seen.insert(ty.to_string()) {
        return false;
    }
    if depth >= MAX_FN_HOLDER_DEPTH {
        return true;
    }
    let record = table.record_instance(ty).map(|(_, fields)| fields).unwrap_or_default();
    let choice = table.choice_instance(ty).map(|(_, variants)| variants).unwrap_or_default();
    let mut fields = record.into_iter().chain(choice.into_iter().flat_map(|v| v.fields));
    fields.any(|f| holds_fn_in(table, &f.ty, seen, depth + 1))
}

/// Adds `origins` to the borrow recorded for binding `id` (creating it, even empty). A
/// re-binding never drops what the binding may still hold on another path: an `if` that
/// skips the assignment, or the previous iteration of a loop.
pub(super) fn merge_borrow(map: &mut BTreeMap<u64, SliceBorrow>, id: u64, name: &str, origins: Vec<(String, u64)>) {
    let entry = map.entry(id).or_insert_with(|| SliceBorrow { name: name.to_string(), origins: Vec::new() });
    for origin in origins {
        if !entry.origins.contains(&origin) {
            entry.origins.push(origin);
        }
    }
}

/// Direct sub-expressions and nested blocks of a statement (match arms excluded).
pub(super) fn stmt_parts(stmt: &Stmt) -> (Vec<&Expr>, Vec<&[Stmt]>) {
    match stmt {
        Stmt::Let { value: e, .. } | Stmt::Expr { expr: e, .. } | Stmt::Return { value: Some(e), .. } => {
            (vec![e], Vec::new())
        }
        Stmt::Assign { target, value, .. } => (vec![target, value], Vec::new()),
        Stmt::If { cond, then_body, else_body, .. } => (vec![cond], vec![then_body, else_body]),
        Stmt::While { cond, body, .. } => (vec![cond], vec![body]),
        Stmt::ForRange { start, end, body, .. } => (vec![start, end], vec![body]),
        Stmt::Match { scrutinee, arms, .. } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
        Stmt::Defer { body, .. } => (Vec::new(), vec![body]),
        Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => (Vec::new(), Vec::new()),
    }
}

/// Direct sub-expressions and nested blocks of an expression (closure bodies excluded).
pub(super) fn expr_parts(expr: &Expr) -> (Vec<&Expr>, Vec<&[Stmt]>) {
    match expr {
        Expr::UnitWrap { expr: e, .. }
        | Expr::Cast { expr: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Try { expr: e, .. } => (vec![e], Vec::new()),
        Expr::Binary { lhs, rhs, .. } => (vec![lhs, rhs], Vec::new()),
        Expr::Call { args, .. } => (args.iter().map(|a| &a.expr).collect(), Vec::new()),
        Expr::MethodCall { receiver: r, args, .. } | Expr::CallExpr { callee: r, args, .. } => {
            (std::iter::once(r.as_ref()).chain(args.iter().map(|a| &a.expr)).collect(), Vec::new())
        }
        Expr::If { cond, then_body, else_body, .. } => (vec![cond], vec![then_body, else_body]),
        Expr::Match { scrutinee, arms, .. } => (vec![scrutinee], arms.iter().map(|a| a.body.as_slice()).collect()),
        Expr::ArrayLit { elements, .. } => (elements.iter().collect(), Vec::new()),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) | Expr::Closure { .. } => {
            (Vec::new(), Vec::new())
        }
    }
}

/// Value-producing tail expressions of an `if` / `match` expression's branches.
pub(super) fn branch_tails(expr: &Expr) -> Vec<&Expr> {
    let (_, blocks) = expr_parts(expr);
    blocks
        .into_iter()
        .filter_map(|b| match b.last() {
            Some(Stmt::Expr { expr, .. }) => Some(expr),
            _ => None,
        })
        .collect()
}

impl SymbolTable {
    /// `SuspendPoly` instantiation: `sig(ho(cb)) = sig(ho) ∪ sig(cb)`.
    #[must_use]
    pub fn inst_ho_effects(ho_effects: &EffectSet, cb_effects: &EffectSet) -> EffectSet {
        EffectSet { effects: ho_effects.effects.union(&cb_effects.effects).cloned().collect() }
    }

    /// `may_suspend`: an `io` or `net` effect may block or suspend the caller.
    #[must_use]
    pub fn may_suspend(effects: &EffectSet) -> bool {
        effects.contains_any(&crate::builtins::effects::SUSPEND_EFFECTS)
    }
}

impl FnChecker<'_> {
    /// Outer locals a closure literal captures, with the modes `closures` types it with.
    // @sace-calls syntactic_captures
    pub(super) fn captures_of(&self, params: &[Param], body: &[Stmt]) -> BTreeMap<String, ParamMode> {
        let mut captures = syntactic_captures(params, body);
        captures.retain(|name, _| self.locals.contains_key(name));
        captures
    }

    /// `name` is one of the checked function's own parameters (not a shadowing local).
    pub(super) fn is_own_param(&self, name: &str, binding: &LocalBinding) -> bool {
        binding.scope == 0 && self.sig.params.iter().any(|p| p.name == name)
    }

    /// `name` is one of the checked function's own borrowed (non-`take`, or polymorphic `FnOnce`) callbacks:
    /// it may be a closure of the caller that borrows the caller's storage.
    // @sace-calls is_own_param
    // @sace-calls holds_fn
    fn is_borrowed_fn_param(&self, name: &str, binding: &LocalBinding) -> bool {
        holds_fn(self.table, &binding.ty)
            && self.is_own_param(name, binding)
            && !self.sig.params.iter().any(|p| p.name == name && p.mode == ParamMode::Take && !super::fn_types::is_ho_param(p))
    }

    /// Why a closure of erased family `own` with `captures` cannot escape (if it cannot), and
    /// the storage it borrows.
    // @sace-calls holds_family
    fn capture_borrows(&self, captures: &BTreeMap<String, ParamMode>, own: &TypeExpr) -> (Option<String>, Vec<(String, u64)>) {
        let (mut why, mut origins) = (None, Vec::new());
        for (name, mode) in captures {
            let Some(b) = self.locals.get(name) else { continue };
            let borrowed = self.slice_borrows.get(&b.id);
            let reason = if *mode == ParamMode::Edit {
                format!("captures `{name}` by `edit` borrow (a dangling stack mutable borrow once it escapes)")
            } else if !self.table.type_may_escape(&b.ty) {
                format!("captures borrowed view `{name}: {}` (a non-escaping `Slice` / `StrSlice`)", b.ty)
            } else if borrowed.is_some() {
                format!("captures non-escaping closure `{name}`")
            // @sace-calls is_borrowed_fn_param
            } else if self.is_borrowed_fn_param(name, b) {
                format!("captures borrowed function parameter `{name}` (it may capture its caller's storage)")
            // A first-class value would be a payload of its own `Fn` family (`P1-19`).
            } else if holds_family(self.table, &b.ty, own, &mut BTreeSet::new(), 0) {
                format!("captures `{name}: {}`, which holds a closure of its own type (a self-referential closure is never a first-class value)", b.ty)
            } else {
                continue;
            };
            match borrowed {
                Some(borrow) if *mode != ParamMode::Edit => origins.extend(borrow.origins.iter().cloned()),
                _ => origins.push((name.clone(), b.id)),
            }
            why = why.or(Some(reason));
        }
        (why, origins)
    }

    /// Why a closure-valued expression must not escape, and the storage it borrows: a closure
    /// literal with an `edit` / view / borrowed-callback capture, a local bound to one, a
    /// borrowed (non-`take`) function parameter, an `if` / `match` with such a branch value,
    /// or a call that may hand such an argument back (`id(f)`).
    // @sace-calls captures_of
    // @sace-calls capture_borrows
    // @sace-calls erased_closure_type
    // @sace-calls is_borrowed_fn_param
    // @sace-calls branch_tails
    // @sace-calls call_result_borrows
    // @sace-calls may_hold_fn
    pub(super) fn closure_borrows(&self, expr: &Expr) -> Option<(String, Vec<(String, u64)>)> {
        match expr {
            Expr::Closure { params, ret_type, body, .. } => match self.capture_borrows(&self.captures_of(params, body), &erased_closure_type(params, ret_type)) {
                (Some(why), origins) => Some((why, origins)),
                (None, _) => None,
            },
            Expr::Var(name, _) => {
                let b = self.locals.get(name).filter(|b| holds_fn(self.table, &b.ty))?;
                if let Some(borrow) = self.slice_borrows.get(&b.id) {
                    let why = "borrows local storage through an `edit` or borrowed-view capture".to_string();
                    return Some((why, borrow.origins.clone()));
                }
                self.is_borrowed_fn_param(name, b).then(|| {
                    let why = "is a borrowed function parameter (it may capture its caller's storage)".to_string();
                    (why, vec![(name.clone(), b.id)])
                })
            }
            Expr::If { .. } | Expr::Match { .. } => Self::union_borrows(branch_tails(expr).into_iter().filter_map(|t| self.closure_borrows(t))),
            Expr::Call { .. } | Expr::CallExpr { .. } | Expr::MethodCall { .. } => self.call_result_borrows(expr),
            // A field (`b.val`) or `try` payload holds what its base holds.
            Expr::FieldAccess { base, .. } if self.may_hold_fn(expr) => self.closure_borrows(base),
            Expr::Try { expr: inner, .. } => self.closure_borrows(inner),
            _ => None,
        }
    }

    /// The first reason and every borrowed origin of several borrowing values.
    fn union_borrows(found: impl Iterator<Item = (String, Vec<(String, u64)>)>) -> Option<(String, Vec<(String, u64)>)> {
        let found: Vec<_> = found.collect();
        let why = found.first()?.0.clone();
        Some((why, found.into_iter().flat_map(|(_, origins)| origins).collect()))
    }

    /// The declared result type of a call through a local function value, a declaration, a
    /// polymorphic or monomorphic built-in, a closure literal, a function-valued place
    /// (`(h.cb)()`), an interface method or a record's `Fn` field (`h.cb()`).
    // @sace-calls poly_builtin_sig
    // @sace-calls builtin_fn_sig
    // @sace-calls shadowed_callee
    // @sace-calls value_type
    // @sace-calls record_instance
    pub(super) fn call_result_type(&self, expr: &Expr) -> Option<TypeExpr> {
        let fn_ret = |ty: &TypeExpr| match ty {
            TypeExpr::Fn { ret, .. } => Some(ret.as_ref().clone()),
            _ => None,
        };
        match expr {
            Expr::Call { callee, .. } => {
                let declared = self.shadowed_callee(callee).unwrap_or_else(|| callee.clone());
                self.locals
                    .get(callee)
                    .and_then(|b| fn_ret(&b.ty))
                    .or_else(|| self.table.functions.get(&declared).map(|s| s.ret.clone()))
                    .or_else(|| poly_builtin_sig(callee).or_else(|| builtin_fn_sig(callee)).map(|s| s.ret))
            }
            Expr::CallExpr { callee, .. } => match callee.as_ref() {
                Expr::Closure { ret_type, .. } => Some(ret_type.as_ref().clone()),
                place => self.value_type(place).as_ref().and_then(fn_ret),
            },
            Expr::MethodCall { receiver, method, .. } => {
                let recv = self.value_type(receiver)?;
                if let TypeExpr::Named(iface) = &recv
                    && let Some(decl) = self.table.interfaces.get(iface)
                {
                    return decl.methods.iter().find(|m| m.name == *method).map(|m| m.ret.clone());
                }
                let (_, fields) = self.table.record_instance(&recv)?;
                fields.iter().find(|f| f.name == *method).and_then(|f| fn_ret(&f.ty))
            }
            _ => None,
        }
    }

    /// A call whose declared result may be one of its arguments (a type holding a function,
    /// `keep(f)`, or an opaque type parameter, `id(f)`) borrows whatever those arguments borrow. A callee's own result
    /// never borrows: a closure or function cannot return a borrowing closure (see above).
    // @sace-calls call_result_type
    // @sace-calls union_borrows
    // @sace-calls holds_fn
    fn call_result_borrows(&self, expr: &Expr) -> Option<(String, Vec<(String, u64)>)> {
        let ret = self.call_result_type(expr)?;
        if !(ret.has_type_param() || holds_fn(self.table, &ret)) {
            return None;
        }
        let args = match expr {
            Expr::Call { args, .. } | Expr::CallExpr { args, .. } | Expr::MethodCall { args, .. } => args,
            _ => return None,
        };
        Self::union_borrows(args.iter().filter_map(|a| self.closure_borrows(&a.expr)))
    }

    /// Records a function-holding local bound (or re-bound) to a borrowing closure as a live
    /// borrow of the storage it captures, so it is never returned or stored and its `edit` /
    /// view captures are not mutated underneath it.
    // @sace-calls closure_borrows
    // @sace-calls note_closure_edits
    // @sace-calls holds_fn
    // @sace-calls merge_borrow
    pub(super) fn note_closure_binding(&mut self, name: &str, value: &Expr) {
        self.note_closure_edits(name, value);
        let Some(id) = self.locals.get(name).filter(|b| holds_fn(self.table, &b.ty)).map(|b| b.id) else { return };
        let Some((_, origins)) = self.closure_borrows(value) else { return };
        merge_borrow(&mut self.slice_borrows, id, name, origins);
    }

    /// Before a loop body is checked, records each closure re-binding inside it: a later
    /// iteration runs the body with the closure the previous iteration bound.
    // @sace-calls note_closure_binding
    // @sace-calls stmt_parts
    pub(super) fn note_loop_rebindings(&mut self, body: &[Stmt]) {
        for stmt in body {
            if let Stmt::Assign { target: Expr::Var(root, _), value, .. } = stmt {
                self.note_closure_binding(root, value);
            }
            for nested in stmt_parts(stmt).1 {
                self.note_loop_rebindings(nested);
            }
            if let Stmt::Match { arms, .. } = stmt {
                arms.iter().for_each(|arm| self.note_loop_rebindings(&arm.body));
            }
        }
    }

    /// Rejects a borrowing closure (literal, local, parameter or branch value) reaching an
    /// escaping position.
    // @sace-calls closure_borrows
    // @sace-calls canon_type
    fn check_escaping_value(&mut self, expr: &Expr, site: &str) {
        let Some((why, _)) = self.closure_borrows(expr) else { return };
        let shown = match expr {
            Expr::Closure { params, ret_type, effects, .. } => {
                let params = params.iter().map(|p| FnParamType { mode: p.mode, ty: p.ty.clone() }).collect();
                let ty = TypeExpr::Fn { params, ret: ret_type.clone(), effects: effects.clone(), once: false };
                SymbolTable::canon_type(&ty).to_string()
            }
            Expr::Var(name, _) => name.clone(),
            Expr::Call { .. } | Expr::CallExpr { .. } | Expr::MethodCall { .. } => "call result".to_string(),
            Expr::FieldAccess { field, .. } => format!(".{field}"),
            Expr::Try { .. } => "`try` value".to_string(),
            _ => "branch value".to_string(),
        };
        self.push(
            expr.span(),
            format!("escaping closure `{shown}` {site}, but it {why}"),
            Some("capture by value (`read`) or move with `take` (a callee that keeps a callback takes it with `take`), or only call the closure locally".to_string()),
        );
    }

    /// Closure sites of one expression; `site` describes how its value escapes, if it does.
    /// Nested statement blocks are left to `check_stmts`, which visits them itself.
    // @sace-calls check_escaping_value
    // @sace-calls check_closure_secrets (closure_taint)
    // @sace-calls scan_call_arg
    // @sace-calls opaque_param_sites
    // @sace-calls check_first_class_edits
    fn scan_closure_sites(&mut self, expr: &Expr, site: Option<&str>) {
        if let Some(site) = site {
            self.check_escaping_value(expr, site);
        }
        if matches!(expr, Expr::If { .. } | Expr::Match { .. }) {
            self.check_first_class_edits(expr, "be an `if` / `match` result (the branch picks a closure at run time)");
        }
        let table = self.table;
        match expr {
            Expr::Closure { params, ret_type, body, .. } => self.check_closure_secrets(params, ret_type, body),
            Expr::Call { callee, args, .. } => {
                let stores = crate::builtins::poly::stores_args(callee)
                    || table.records.contains_key(callee)
                    || table.variants_to_choice.contains_key(callee);
                // A result that may be an argument escapes with it: `check_escaping_value` above
                // judged the whole call through `call_result_borrows`.
                let arg_site = stores.then_some("is stored in a record, choice or container");
                // A generic callee may store an argument it receives at an opaque type.
                let opaque = self.opaque_param_sites(callee, args.len());
                // @sace-calls keeps_take_arg
                for (i, (arg, generic)) in args.iter().zip(opaque).enumerate() {
                    self.scan_call_arg(arg, generic.as_deref().or(arg_site), self.keeps_take_arg(callee, i));
                }
            }
            Expr::MethodCall { receiver: callee, args, .. } | Expr::CallExpr { callee, args, .. } => {
                self.scan_closure_sites(callee, None);
                for arg in args {
                    self.scan_call_arg(arg, None, true);
                }
            }
            Expr::ArrayLit { elements, .. } => {
                elements.iter().for_each(|e| self.scan_closure_sites(e, Some("is stored in an array")));
            }
            Expr::Try { expr: inner, .. } => self.scan_closure_sites(inner, site),
            // Branch tails escape with the branch (checked above); `check_stmts` visits them.
            _ => expr_parts(expr).0.into_iter().for_each(|e| self.scan_closure_sites(e, None)),
        }
    }

    /// One call argument: a `take` argument the callee `keeps` (may store) escapes.
    // @sace-calls scan_closure_sites
    fn scan_call_arg(&mut self, arg: &CallArg, site: Option<&str>, keeps: bool) {
        let moved = (keeps && arg.mode == ParamMode::Take).then_some("is moved (`take`) into a callee that may keep it");
        self.scan_closure_sites(&arg.expr, moved.or(site));
    }

    /// Statement hook: escape safety at `return` and at stores into places that outlive the
    /// current block, plus higher-order effects and `Secret<T>` taint of every closure.
    // @sace-calls scan_closure_sites
    // @sace-calls check_first_class_edits
    pub(super) fn check_closure_stmt(&mut self, stmt: &Stmt) {
        // Re-assigning a function local makes it a first-class `Fn` value, before and after.
        if let Stmt::Assign { target: Expr::Var(root, _), value, .. } = stmt
            && let Some(id) = self.locals.get(root).filter(|b| holds_fn(self.table, &b.ty)).map(|b| b.id)
        {
            let held = self.closure_edits.get(&id).and_then(|e| e.origins.first()).map(|(name, _)| name.clone());
            match held {
                Some(name) => self.push(
                    stmt.span(),
                    format!("cannot re-assign `{root}`: it holds a closure capturing `{name}` by `edit`, which cannot become a first-class `Fn` value"),
                    Some(format!("bind each closure with its own `let`, or capture `{name}` by value")),
                ),
                None => self.check_first_class_edits(value, "be assigned to a variable (a re-assigned closure is a first-class value)"),
            }
        }
        let site = match stmt {
            Stmt::Return { .. } => Some("is returned"),
            Stmt::Assign { target, .. } => {
                let outer = target.root_var().and_then(|r| self.locals.get(r)).is_none_or(|b| b.scope < self.depth);
                (outer || matches!(target, Expr::FieldAccess { .. })).then_some("is stored in a place that outlives it")
            }
            _ => None,
        };
        // Only the stored value escapes (an assignment's target and conditions do not).
        let (exprs, _) = stmt_parts(stmt);
        let last = exprs.len().saturating_sub(1);
        for (i, expr) in exprs.into_iter().enumerate() {
            self.scan_closure_sites(expr, site.filter(|_| i == last));
        }
    }
}

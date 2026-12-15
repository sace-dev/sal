//! Checked closures (`proofs/SAL/Phase1/ClosuresModel.lean`).
//!
//! A closure captures each free outer local by the weakest mode its body needs: `take`
//! when the body moves it (`take x`) or it is a linear `must` value, `edit` when the body
//! mutates it (`x = ...`, `x.f = ...`, `edit x`), otherwise `read`. A `take` capture
//! consumes the outer binding when the closure is created (`captureMust`); a closure with
//! any `take` capture is single-use (`FnOnce`), and calling it consumes it (`invoke`).
//! The body is checked in a child scope holding only its captures and parameters.

use super::handles::is_handle_mutator;
use super::fn_types::{fn_value_sig, is_once};
use super::resolve::Resolver;
use super::slices::SliceBorrow;
use super::{FnChecker, LocalBinding, check_sig};
use crate::ast::{
    CallArg, EffectSet, Expr, FnParamType, FnSig, MatchArm, Param, ParamMode, Pattern, Span, Stmt, TypeExpr,
    Visibility, qualify,
};
use std::collections::{BTreeMap, BTreeSet};

/// Every free name of a closure body (outer locals, but also functions and variants) with
/// the strongest mode the body uses it in. Callers keep only the names of outer locals.
// @sace-calls stmts
pub(super) fn syntactic_captures(params: &[Param], body: &[Stmt]) -> BTreeMap<String, ParamMode> {
    let mut scan = CaptureScan { bound: params.iter().map(|p| p.name.clone()).collect(), out: BTreeMap::new() };
    scan.stmts(body);
    scan.out
}

/// Free-variable scan mirroring the resolver's scoping: `let`s, loop variables, match
/// bindings and nested closure parameters are bound for the rest of their block.
struct CaptureScan {
    bound: BTreeSet<String>,
    out: BTreeMap<String, ParamMode>,
}

impl CaptureScan {
    fn mark(&mut self, name: &str, mode: ParamMode) {
        if !self.bound.contains(name) {
            let slot = self.out.entry(name.to_string()).or_insert(mode);
            *slot = (*slot).max(mode);
        }
    }

    // @sace-calls stmts
    fn scoped(&mut self, names: impl IntoIterator<Item = String>, stmts: &[Stmt]) {
        let saved = self.bound.clone();
        self.bound.extend(names);
        self.stmts(stmts);
        self.bound = saved;
    }

    // @sace-calls mark, expr, scoped, arms
    fn stmts(&mut self, stmts: &[Stmt]) {
        for stmt in stmts {
            match stmt {
                Stmt::Let { name, value, .. } => {
                    self.expr(value);
                    self.bound.insert(name.clone());
                }
                Stmt::Assign { target, value, .. } => {
                    if let Some(root) = target.root_var() {
                        self.mark(root, ParamMode::Edit);
                    }
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::If { cond, then_body, else_body, .. } => {
                    self.expr(cond);
                    self.scoped([], then_body);
                    self.scoped([], else_body);
                }
                Stmt::While { cond, body, .. } => {
                    self.expr(cond);
                    self.scoped([], body);
                }
                Stmt::ForRange { var, start, end, body, .. } => {
                    self.expr(start);
                    self.expr(end);
                    self.scoped([var.clone()], body);
                }
                Stmt::Match { scrutinee, arms, .. } => {
                    self.expr(scrutinee);
                    self.arms(arms);
                }
                Stmt::Return { value: Some(value), .. } | Stmt::Expr { expr: value, .. } => self.expr(value),
                Stmt::Defer { body, .. } => self.scoped([], body),
                Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    // @sace-calls scoped
    fn arms(&mut self, arms: &[MatchArm]) {
        for arm in arms {
            let bindings = match &arm.pattern {
                Pattern::Variant { bindings, .. } => bindings.clone(),
                Pattern::Wildcard | Pattern::Int(_) | Pattern::UInt128(_) | Pattern::Bool(_) => Vec::new(),
            };
            self.scoped(bindings, &arm.body);
        }
    }

    // @sace-calls mark, expr
    fn arg(&mut self, arg: &CallArg) {
        match (arg.mode, &arg.expr) {
            (ParamMode::Take, Expr::Var(name, _)) => self.mark(name, ParamMode::Take),
            (ParamMode::Edit, place) => {
                if let Some(root) = place.array_place().0.root_var() {
                    self.mark(root, ParamMode::Edit);
                }
            }
            _ => {}
        }
        self.expr(&arg.expr);
    }

    // @sace-calls is_handle_mutator
    // @sace-calls mark, arg, scoped, arms
    fn expr(&mut self, expr: &Expr) {
        match expr {
            Expr::Var(name, _) => self.mark(name, ParamMode::Read),
            Expr::Call { callee, args, .. } => {
                self.mark(callee, ParamMode::Read);
                // A container mutator (`listPush(xs, ..)`) changes its handle operand in place.
                if let Some(root) = args.first().filter(|_| is_handle_mutator(callee)).and_then(|a| a.expr.root_var()) {
                    self.mark(root, ParamMode::Edit);
                }
                args.iter().for_each(|a| self.arg(a));
            }
            Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
                self.expr(receiver);
                args.iter().for_each(|a| self.arg(a));
            }
            Expr::Closure { params, body, .. } => self.scoped(params.iter().map(|p| p.name.clone()), body),
            Expr::If { cond, then_body, else_body, .. } => {
                self.expr(cond);
                self.scoped([], then_body);
                self.scoped([], else_body);
            }
            Expr::Match { scrutinee, arms, .. } => {
                self.expr(scrutinee);
                self.arms(arms);
            }
            Expr::ArrayLit { elements, .. } => elements.iter().for_each(|e| self.expr(e)),
            Expr::UnitWrap { expr: inner, .. }
            | Expr::Cast { expr: inner, .. }
            | Expr::Unary { expr: inner, .. }
            | Expr::FieldAccess { base: inner, .. }
            | Expr::Old { expr: inner, .. }
            | Expr::Try { expr: inner, .. } => self.expr(inner),
            Expr::Binary { lhs, rhs, .. } => {
                self.expr(lhs);
                self.expr(rhs);
            }
            Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
        }
    }
}

impl Resolver<'_> {
    /// A closure's parameter types resolve like a signature's; its parameters shadow
    /// declarations inside its body only.
    // @sace-calls ty, stmts
    pub(super) fn closure_expr(&mut self, params: &mut [Param], ret: &mut TypeExpr, body: &mut [Stmt]) {
        let saved = self.locals.clone();
        for param in params.iter_mut() {
            self.ty(&mut param.ty);
            self.locals.insert(param.name.clone());
        }
        self.ty(ret);
        self.stmts(body);
        self.locals = saved;
    }
}

/// One outer binding captured by a closure.
struct Capture {
    name: String,
    mode: ParamMode,
    binding: LocalBinding,
}

impl FnChecker<'_> {
    /// The closure's captures over the current locals; linear `must` values move (`take`).
    // @sace-calls syntactic_captures
    fn infer_captures(&self, params: &[Param], body: &[Stmt]) -> Vec<Capture> {
        syntactic_captures(params, body)
            .into_iter()
            .filter_map(|(name, mode)| {
                let binding = self.locals.get(&name)?.clone();
                let mode = if self.table.is_must_type(&binding.ty) { ParamMode::Take } else { mode };
                Some(Capture { name, mode, binding })
            })
            .collect()
    }

    /// Checks each capture against the outer scope and consumes the `take` captures.
    // @sace-calls check_not_borrowed
    fn claim_captures(&mut self, captures: &[Capture], span: Span) {
        for Capture { name, mode, binding } in captures {
            if self.moved_ids.contains(&binding.id) {
                self.push(span, format!("closure captures moved value `{name}` (previously consumed via `take`)"), None);
                continue;
            }
            match mode {
                // A shared capture conflicts with a live exclusive one (`canCapture`).
                // @sace-calls edit_capture_holder
                ParamMode::Read => {
                    if let Some(holder) = self.edit_capture_holder(name, binding.id) {
                        self.push(
                            span,
                            format!("cannot capture `{name}` by `read` while closure `{holder}` holds an `edit` capture of it"),
                            Some(format!("finish using `{holder}` before capturing `{name}` again")),
                        );
                    }
                }
                ParamMode::Edit => {
                    if !binding.mutable {
                        self.push(
                            span,
                            format!("cannot capture immutable binding `{name}` by `edit` in a closure"),
                            Some(format!("declare `{name}` as `let mut` or an `edit` parameter")),
                        );
                    }
                    self.check_not_borrowed(name, span, "capture by `edit`");
                }
                ParamMode::Take => {
                    if self.in_contract {
                        self.push(span, format!("cannot move (`take`) `{name}` into a closure inside a contract clause"), None);
                        continue;
                    }
                    if self.table.is_must_type(&binding.ty) && !binding.is_must {
                        self.push(
                            span,
                            format!("cannot capture borrowed linear `must` value `{name}: {}` by `take`", binding.ty),
                            Some(format!("receive `{name}` as a `take` parameter to move it into a closure")),
                        );
                    }
                    self.check_not_borrowed(name, span, "move (`take`) into a closure");
                    self.mark_must_moved(name, binding.id, span);
                }
            }
        }
    }

    /// Checks a closure literal and returns its `Fn` / `FnOnce` type.
    // @sace-calls infer_captures, claim_captures, check_sig, link_handle_params, check_stmts
    // @sace-calls check_no_unconsumed_must
    // @sace-calls closure_borrows
    // @sace-calls seed_read_only
    pub(super) fn check_closure(
        &mut self,
        params: &[Param],
        ret: &TypeExpr,
        effects: &EffectSet,
        body: &[Stmt],
        span: Span,
    ) -> Option<TypeExpr> {
        let captures = self.infer_captures(params, body);
        self.claim_captures(&captures, span);
        // A captured binding that borrows outer storage (a borrowing closure, a borrowed
        // callback parameter) stays non-escaping inside the body, and so does any nested
        // closure capturing it in turn.
        let borrowed: Vec<String> = captures
            .iter()
            .filter(|c| self.closure_borrows(&Expr::Var(c.name.clone(), span)).is_some())
            .map(|c| c.name.clone())
            .collect();
        // Captured closures keep their `edit` captures; storage the body captures as well is
        // re-keyed to the body's own binding of it.
        let edits: Vec<(String, Vec<(String, u64)>)> = captures
            .iter()
            .filter_map(|c| Some((c.name.clone(), self.closure_edits.get(&c.binding.id)?.origins.clone())))
            .collect();
        let sig = FnSig {
            name: format!("closure in {}", self.sig.name),
            type_params: Vec::new(),
            params: params.to_vec(),
            ret: ret.clone(),
            effects: effects.clone(),
            namespace: self.sig.namespace.clone(),
            visibility: Visibility::Public,
            span,
        };
        check_sig(self.symbol, &sig, self.table, self.diags);
        let table = self.table;
        let mut next_id = self.next_binding_id;
        let mut locals = BTreeMap::new();
        for Capture { name, mode, binding } in &captures {
            let is_must = *mode == ParamMode::Take && table.is_must_type(&binding.ty);
            let mutable = *mode != ParamMode::Read;
            locals.insert(name.clone(), LocalBinding { id: next_id, ty: binding.ty.clone(), mutable, is_must, span: binding.span, scope: 0 });
            next_id += 1;
        }
        for p in params {
            let mutable = matches!(p.mode, ParamMode::Edit | ParamMode::Take);
            let is_must = table.is_must_type(&p.ty) && p.mode == ParamMode::Take;
            locals.insert(p.name.clone(), LocalBinding { id: next_id, ty: p.ty.clone(), mutable, is_must, span: p.span, scope: 0 });
            next_id += 1;
        }
        let mut child = FnChecker {
            symbol: self.symbol,
            sig: &sig,
            table,
            locals,
            moved_ids: BTreeSet::new(),
            next_binding_id: next_id,
            diags: &mut *self.diags,
            in_ensures: false, in_contract: false, spec: None, depth: self.depth,
            loop_stack: Vec::new(), diverged_expr: false,
            slice_borrows: BTreeMap::new(),
            handle_aliases: BTreeMap::new(),
            temp_borrows: Vec::new(),
            closure_edits: BTreeMap::new(),
            call_seed: Vec::new(), deferred_must_ids: BTreeSet::new(), defer_frames: vec![super::defer::DeferFrame::default()], defer_pending_mutated: BTreeSet::new(), in_defer: false, legacy_handles: BTreeMap::new(), read_only: BTreeSet::new(),
        };
        child.link_handle_params();
        child.seed_read_only(captures.iter().filter(|c| c.mode == ParamMode::Read).map(|c| c.name.as_str()));
        for Capture { name, binding, .. } in &captures {
            if let (Some(family), Some(id)) = (self.legacy_handles.get(&binding.id), child.locals.get(name).map(|b| b.id)) {
                child.legacy_handles.insert(id, family);
            }
        }
        for name in borrowed {
            if let Some(id) = child.locals.get(&name).map(|b| b.id) {
                child.slice_borrows.insert(id, SliceBorrow { name, origins: Vec::new() });
            }
        }
        for (name, origins) in edits {
            let Some(id) = child.locals.get(&name).map(|b| b.id) else { continue };
            let rekey = |(n, oid): (String, u64)| match captures.iter().find(|c| c.name == n && c.binding.id == oid) {
                Some(_) => child.locals.get(&n).map_or((n.clone(), oid), |b| (n.clone(), b.id)),
                None => (n, oid),
            };
            let origins = origins.into_iter().map(rekey).collect();
            child.closure_edits.insert(id, SliceBorrow { name, origins });
        }
        let returned = child.check_stmts(body);
        child.pop_defer_frame(!returned, span);
        if !returned {
            child.check_no_unconsumed_must(span);
            if !table.types_equal(ret, &TypeExpr::unit()) {
                child.push(span, format!("closure returns `{ret}` but not all control-flow paths return a value"), None);
            }
        }
        self.next_binding_id = child.next_binding_id;
        let fn_params = params.iter().map(|p| FnParamType { mode: p.mode, ty: p.ty.clone() }).collect();
        let once = captures.iter().any(|c| c.mode == ParamMode::Take);
        Some(TypeExpr::Fn { params: fn_params, ret: Box::new(ret.clone()), effects: Box::new(effects.clone()), once })
    }

    /// Calls the function-typed local `name`; a single-use `FnOnce` is consumed.
    // @sace-calls check_call_against_sig
    // @sace-calls fn_value_sig
    // @sace-calls is_once
    // @sace-calls seed_closure_call
    // @sace-calls live_closure_edits
    fn call_fn_binding(&mut self, name: &str, binding: &LocalBinding, args: &[CallArg], span: Span) -> Option<TypeExpr> {
        if self.moved_ids.contains(&binding.id) {
            self.push(span, format!("use of moved value `{name}` (a single-use `FnOnce` is consumed by its first call)"), None);
        }
        let once = is_once(&binding.ty);
        if once && self.in_contract {
            self.push(span, format!("cannot call single-use `{name}: {}` inside a contract clause", binding.ty), None);
        } else if once && !binding.is_must {
            self.push(
                span,
                format!("cannot call single-use `{name}: {}` through a borrowed binding", binding.ty),
                Some(format!("receive `{name}` as a `take` parameter or bind it with `let`")),
            );
        }
        let sig = fn_value_sig(name, &binding.ty, span)?;
        // The closure mutates its `edit` captures during the call: no argument may alias them.
        self.seed_closure_call(self.live_closure_edits(binding.id), span);
        let ret = self.check_call_against_sig(&sig, args, span, None);
        if once && !self.in_contract {
            self.mark_must_moved(name, binding.id, span);
        }
        ret
    }

    /// `name(args)` where `name` is a local of function type; `None` for any other callee.
    // @sace-calls call_fn_binding
    pub(super) fn check_local_fn_call(
        &mut self,
        name: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
    ) -> Option<Option<TypeExpr>> {
        let binding = self.locals.get(name).filter(|b| matches!(b.ty, TypeExpr::Fn { .. }))?.clone();
        if !type_args.is_empty() {
            self.push(span, format!("function value `{name}` takes no type arguments"), None);
        }
        Some(self.call_fn_binding(name, &binding, args, span))
    }

    /// The declaration `callee` names when a local of another type shadows it in source: the
    /// resolver leaves callees that are locals unqualified, so look in the own namespace.
    pub(super) fn shadowed_callee(&self, callee: &str) -> Option<String> {
        if callee.contains("::") || !self.locals.contains_key(callee) {
            return None;
        }
        let qualified = qualify(&self.sig.namespace, callee);
        let table = self.table;
        let declared = table.functions.contains_key(&qualified)
            || table.records.contains_key(&qualified)
            || table.variants_to_choice.contains_key(&qualified);
        (qualified != callee && declared).then_some(qualified)
    }

    /// `callee(args)` for an arbitrary function-valued callee expression.
    // @sace-calls call_fn_binding, call_fn_value, check_expr_for_sink
    pub(super) fn check_call_expr(&mut self, callee: &Expr, args: &[CallArg], span: Span) -> Option<TypeExpr> {
        if let Expr::Var(name, _) = callee
            && let Some(binding) = self.locals.get(name).filter(|b| matches!(b.ty, TypeExpr::Fn { .. })).cloned()
        {
            return self.call_fn_binding(name, &binding, args, span);
        }
        let is_place = callee.root_var().is_some();
        let ty = if is_place { self.check_expr(callee) } else { self.check_expr_for_sink(callee, None) }?;
        self.call_fn_value(callee, &ty, args, span)
    }
    /// Calls the already-checked value of `callee`, of type `ty`: a `(h.cb)(x)` callee or the
    /// `h.cb` field a record method call `h.cb(x)` names. A single-use `FnOnce` field path is
    /// rejected, since calling it would consume it in place.
    // @sace-calls check_call_against_sig, closure_edit_origins
    // @sace-calls fn_value_sig
    // @sace-calls seed_closure_call
    // @sace-calls is_once
    pub(super) fn call_fn_value(&mut self, callee: &Expr, ty: &TypeExpr, args: &[CallArg], span: Span) -> Option<TypeExpr> {
        let Some(sig) = fn_value_sig("closure value", ty, span) else {
            self.push(span, format!("cannot call a value of non-function type `{ty}`"), None);
            return None;
        };
        if callee.root_var().is_some() && is_once(ty) {
            self.push(
                span,
                format!("cannot call single-use `{ty}` through a field path"),
                Some("move the closure into a local binding and call that".to_string()),
            );
        }
        self.seed_closure_call(self.closure_edit_origins(callee).into_iter().map(|(name, _)| name).collect(), span);
        self.check_call_against_sig(&sig, args, span, None)
    }
}

use super::alias::{PlaceAccess, record_arg_access};
use super::bitwise::{check_popcount_builtin_call, check_rotate_builtin_call};
use super::builtins::{check_array_builtin_call, check_assert_builtin_call, check_builtin_variant_call};
use super::exprs::{collect_expr_root_vars, expr_contains_try};
use super::fn_types::{clamp_effects, is_ho_param};
use super::generics::Infer;
use super::{FnChecker, table};
use crate::ast::{CallArg, Expr, FnSig, Param, ParamMode, Span, TypeExpr};
use crate::builtins::effects::SECRET_SINK_EFFECTS;
use crate::builtins::poly::is_rvalue_sink;
use std::collections::BTreeSet;

#[derive(Default)]
pub(super) struct CallAliasTracker {
    /// Field-path accesses of the arguments checked so far.
    pub(super) accesses: Vec<PlaceAccess>,
    pub(super) taken_roots: BTreeSet<String>,
    pub(super) all_roots: BTreeSet<String>,
}

impl<'a> FnChecker<'a> {
    // @sace-calls impure_spec_call
    fn check_call_effects(&mut self, sig: &FnSig, span: Span) {
        if self.impure_spec_call(sig) {
            self.push(span, "specification expressions must be pure (no effects or edit)".to_string(), None);
        }
        if !sig.effects.is_subset_of(&self.sig.effects) {
            let missing: Vec<&String> = sig
                .effects
                .effects
                .difference(&self.sig.effects.effects)
                .collect();
            self.push(
                span,
                format!(
                    "effect violation: `{}` (effects {}) cannot call `{}` (effects {}); missing {:?}",
                    self.sig.name, self.sig.effects, sig.name, sig.effects, missing
                ),
                Some(format!(
                    "add missing effect(s) to `{}` or refactor to a pure helper",
                    self.sig.name
                )),
            );
        }
    }

    pub(super) fn check_try_with_must_args(&mut self, args: &[CallArg], arg_is_must: &[bool], span: Span) {
        // @sace-calls expr_contains_try
        let has_try: Vec<bool> = args.iter().map(|a| expr_contains_try(&a.expr)).collect();
        let conflict = has_try.iter().enumerate().any(|(i, &is_try)| {
            is_try
                && arg_is_must
                    .iter()
                    .enumerate()
                    .any(|(j, &is_must)| i != j && is_must)
        });
        if conflict {
            self.push(
                span,
                "cannot combine `try` with linear `must` argument in the same call or constructor; bind the `try` result first",
                Some("bind `let v = try ...` before moving or constructing linear `must` values".to_string()),
            );
        }
    }

    /// Checks one argument; `expected` is the (instantiated) parameter type, or `None` while
    /// it still mentions an unbound type parameter (then the caller unifies instead).
    fn check_call_arg_value(
        &mut self,
        sig: &FnSig,
        arg: &CallArg,
        param: &Param,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        // Exclusive views exist only for the dynamic extent of an edit argument.
        if param.mode == ParamMode::Edit && arg.mode != ParamMode::Take
            && let Expr::Call { callee, args, type_args, span } = &arg.expr
            && matches!(callee.as_str(), "asEditSlice" | "subSliceEdit")
            && !self.table.functions.contains_key(callee) && !self.locals.contains_key(callee)
        {
            if self.in_contract {
                self.push(*span, "cannot edit a slice in a contract", None);
            }
            let ty = self.check_poly_builtin(callee, type_args, args, *span, expected).flatten();
            if let (Some(actual), Some(want)) = (&ty, expected) {
                self.check_arg_assignable(sig, arg, param, actual, want);
            }
            return ty;
        }
        if arg.mode != param.mode {
            self.push(
                arg.span,
                format!("argument for `{}` expects mode `{}`, got `{}`", param.name, param.mode, arg.mode),
                Some(format!("pass argument with `{}` mode", param.mode)),
            );
        }
        if self.in_contract && (arg.mode == ParamMode::Take || param.mode == ParamMode::Take) {
            self.push(
                arg.span,
                "cannot move (`take`) a value inside a `requires`/`ensures` contract clause",
                None,
            );
        }
        let rvalue_sink = is_rvalue_sink(&sig.name)
            && !self.table.functions.contains_key(&sig.name)
            && sig.params.first().is_some_and(|first| std::ptr::eq(first, param))
            && arg.expr.root_var().is_none();
        // @sace-calls check_expr_for_sink
        // @sace-calls type_assignable
        let arg_ty = match (&arg.mode, &arg.expr) {
            (ParamMode::Edit, Expr::Var(name, at)) if self.locals.contains_key(name) =>
                self.borrow_local(name, *at),
            // @sace-calls check_take_var
            (ParamMode::Take, Expr::Var(vname, vspan)) => self.check_take_var(vname, *vspan, arg.span, expected),
            _ if param.mode == ParamMode::Take || rvalue_sink => self.check_expr_for_sink(&arg.expr, expected),
            _ => self.check_expr_expected(&arg.expr, expected),
        };
        if let Some(actual) = &arg_ty {
            // @sace-calls check_arg_assignable
            if let Some(want) = expected {
                self.check_arg_assignable(sig, arg, param, actual, want);
            }
            if table::contains_secret(self.table, actual)
                && sig.effects.contains_any(&SECRET_SINK_EFFECTS)
            {
                self.push(
                    arg.span,
                    format!("information-flow violation: cannot pass `{actual}` into `{}` with effects {}", sig.name, sig.effects),
                    Some("redact or authorize the secret before passing to an I/O sink".to_string()),
                );
            }
        }
        arg_ty
    }

    // @sace-calls record_arg_access
    fn check_call_arg_aliasing(
        &mut self,
        sig_name: &str,
        arg: &CallArg,
        param: &Param,
        tracker: &mut CallAliasTracker,
    ) {
        // @sace-calls check_not_borrowed
        if let Some(root) = arg.expr.root_var()
            && (param.mode != ParamMode::Read || arg.mode == ParamMode::Take)
        {
            let action = if param.mode == ParamMode::Edit { "mutate (`edit`)" } else { "move (`take`)" };
            self.check_not_borrowed(root, arg.span, action);
        }
        if param.mode == ParamMode::Edit {
            match arg.expr.root_var().map(|root| (root, self.locals.get(root).map(|b| b.mutable))) {
                Some((root, Some(true))) => {
                    if let Some(b) = self.locals.get(root)
                        && matches!(&b.ty, TypeExpr::Generic { name, .. } if name == "Slice")
                        && (self.slice_borrows.contains_key(&b.id) || self.in_contract)
                    {
                        self.push(arg.span, "only an edit Slice parameter can be reborrowed for mutation", None);
                    }
                }
                None if matches!(&arg.expr, Expr::Call { callee, .. }
                    if matches!(callee.as_str(), "asEditSlice" | "subSliceEdit")
                        && !self.table.functions.contains_key(callee) && !self.locals.contains_key(callee)) => {}
                Some((root, Some(false))) => self.push(
                    arg.span,
                    format!("cannot pass immutable binding `{root}` as `edit`"),
                    Some(format!("declare `{root}` as `let mut` or `edit`")),
                ),
                // Variants (`Red`, `None`), `Unit` and other non-locals are not places.
                Some((root, None)) => self.push(
                    arg.span,
                    format!("`edit` argument for `{}` must be a mutable variable or field, got `{root}`", param.name),
                    None,
                ),
                None => self.push(
                    arg.span,
                    format!("`edit` argument for `{}` must be a mutable variable or field", param.name),
                    None,
                ),
            }
        }
        record_arg_access(self, sig_name, arg, param.mode, tracker);
    }

    /// A `take name` argument: `name` must be a local variable, not a constant, nullary
    /// variant or `Unit` (an unknown name reports only that it is unknown).
    // @sace-calls check_var
    pub(super) fn check_take_var(&mut self, name: &str, span: Span, arg_span: Span, expected: Option<&TypeExpr>) -> Option<TypeExpr> {
        let before = self.diags.len();
        let ty = self.check_var(name, span, true, expected);
        if !self.locals.contains_key(name) && self.diags.len() == before {
            self.push(arg_span, format!("`take` needs a local variable to move, got `{name}`"), Some(format!("pass `{name}` without `take`")));
        }
        ty
    }

    /// Checks `args` against `sig`. With `infer`, parameter types are instantiated as type
    /// parameters get bound, and each argument's type is unified with its parameter.
    // @sace-calls resolve
    // @sace-calls unify
    // @sace-calls spec_pure
    // @sace-calls check_read_only_arg
    // @sace-calls check_own_copy
    pub(super) fn check_call_against_sig(
        &mut self,
        sig: &FnSig,
        args: &[CallArg],
        span: Span,
        mut infer: Option<&mut Infer>,
    ) -> Option<TypeExpr> {
        // @sace-calls check_try_with_must_args, collect_expr_root_vars
        let seed = std::mem::take(&mut self.call_seed);
        self.check_call_effects(sig, span);
        if self.spec_pure() && !seed.is_empty() {
            self.push(span, "a specification cannot call a closure with edit captures", None);
        }
        if args.len() != sig.params.len() {
            self.push(
                span,
                format!("function `{}` expects {} argument(s), got {}", sig.name, sig.params.len(), args.len()),
                None,
            );
            return Some(sig.ret.clone());
        }
        let mut tracker = CallAliasTracker { accesses: seed, ..CallAliasTracker::default() };
        let mut arg_is_must = Vec::with_capacity(args.len());
        // Slice temporaries (`f(asSlice(xs), listDrop(xs))`) borrow for the whole call.
        // @sace-calls temp_view_origins
        let temp_mark = self.temp_borrows.len();
        let temps: Vec<(String, u64)> = args.iter().flat_map(|a| self.temp_view_origins(&a.expr)).collect();
        self.temp_borrows.extend(temps);
        for (arg, param) in args.iter().zip(sig.params.iter()) {
            let before_arg_moved = self.moved_ids.clone();
            let expected = match infer.as_deref() {
                Some(inf) => inf.resolve(&param.ty),
                None => Some(param.ty.clone()),
            };
            let arg_ty = self.check_call_arg_value(sig, arg, param, expected.as_ref());
            // @sace-calls check_alloc_callee_arg
            if let Some(actual) = &arg_ty {
                self.check_alloc_callee_arg(sig, arg, param.mode, actual);
            }
            // @sace-calls check_read_only_arg
            self.check_read_only_arg(arg, param.mode);
            // A `take` parameter owns its argument: `SAL-MIR` deep-clones an `Own`-holding place
            // it cannot move (a borrowed parameter, a field path, a value without `take`) (P1-A2).
            if param.mode == ParamMode::Take && let Some(actual) = &arg_ty {
                self.check_own_copy(&arg.expr, actual, arg.span, arg.mode == ParamMode::Take);
            }
            // A callback unifies by shape; its effects are charged once the parameter resolves.
            // @sace-calls is_ho_param
            // @sace-calls clamp_effects
            if let (Some(inf), None, Some(actual)) = (infer.as_deref_mut(), &expected, &arg_ty) {
                let shape = if is_ho_param(param) { clamp_effects(actual, &param.ty) } else { actual.clone() };
                if !inf.unify(self.table, &param.ty, &shape) {
                    self.push(
                        arg.span,
                        format!("argument `{}` to `{}` expects `{}`, got `{actual}`", param.name, sig.name, param.ty),
                        None,
                    );
                } else if let (true, Some(want)) = (is_ho_param(param), inf.resolve(&param.ty)) {
                    self.check_arg_assignable(sig, arg, param, actual, &want);
                }
            }
            arg_is_must.push(
                arg_ty.as_ref().is_some_and(|t| self.table.is_must_type(t))
                    || expected.as_ref().is_some_and(|t| self.table.is_must_type(t)),
            );
            for prev_root in &tracker.all_roots {
                if arg.expr.root_var() == Some(prev_root.as_str()) {
                    continue;
                }
                if let Some(b) = self.locals.get(prev_root)
                    && !before_arg_moved.contains(&b.id)
                    && self.moved_ids.contains(&b.id)
                {
                    self.push(
                        arg.span,
                        format!("MVS aliasing violation: `{prev_root}` cannot be moved via `take` while also accessed in the same call to `{}`", sig.name),
                        None,
                    );
                }
            }
            let mut arg_roots = BTreeSet::new();
            collect_expr_root_vars(&arg.expr, &mut arg_roots);
            self.check_call_arg_aliasing(&sig.name, arg, param, &mut tracker);
            for root_s in &arg_roots {
                if let Some(b) = self.locals.get(root_s)
                    && !before_arg_moved.contains(&b.id)
                    && self.moved_ids.contains(&b.id)
                {
                    tracker.taken_roots.insert(root_s.clone());
                }
            }
            if !self.in_contract
                && (param.mode == ParamMode::Take || arg.mode == ParamMode::Take)
                && let Some(root) = arg.expr.root_var()
                && let Some(id) = self.locals.get(root).map(|b| b.id)
            {
                self.mark_must_moved(root, id, arg.span);
            }
        }
        self.temp_borrows.truncate(temp_mark);
        self.check_try_with_must_args(args, &arg_is_must, span);
        Some(sig.ret.clone())
    }

    // @sace-calls check_ctor_call
    // @sace-calls check_generic_call
    // @sace-calls check_poly_builtin
    // @sace-calls check_handle_mutation
    pub fn check_call(
        &mut self,
        callee: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        // A local of function type shadows every declaration of the same name.
        // @sace-calls check_local_fn_call
        if let Some(res) = self.check_local_fn_call(callee, type_args, args, span) {
            return res;
        }
        // @sace-calls shadowed_callee
        let shadowed = self.shadowed_callee(callee);
        let callee = shadowed.as_deref().unwrap_or(callee);
        if let Some(res) = self.check_ctor_call(callee, type_args, args, span, expected) {
            return res;
        }
        if let Some(sig) = self.table.functions.get(callee).cloned() {
            return self.check_generic_call(&sig, type_args, args, span, expected).0;
        }
        // @sace-calls check_container_call
        if let Some(res) = self.check_container_call(callee, type_args, args, span, expected) {
            return res;
        }
        if matches!(callee, "asEditSlice" | "subSliceEdit") {
            self.push(span, "an exclusive slice must be passed directly to an edit parameter", None);
        }
        if let Some(res) = self.check_poly_builtin(callee, type_args, args, span, expected) {
            return res;
        }
        if !type_args.is_empty() {
            self.push(span, format!("`{callee}` is not generic and takes no type arguments"), None);
        }
        // @sace-calls check_builtin_variant_call
        // @sace-calls check_array_builtin_call
        if let Some(res) = check_builtin_variant_call(self, callee, args, span, expected) {
            return res;
        }
        if let Some(res) = check_array_builtin_call(self, callee, args, span) {
            return res;
        }
        // @sace-calls check_rotate_builtin_call
        // @sace-calls check_popcount_builtin_call
        // @sace-calls check_assert_builtin_call
        if let Some(res) = check_rotate_builtin_call(self, callee, args, span, expected)
            .or_else(|| check_assert_builtin_call(self, callee, args, span))
            .or_else(|| check_popcount_builtin_call(self, callee, args, span))
        {
            return res;
        }
        if let Some(sig) = super::builtins::builtin_fn_sig(callee) {
            // @sace-calls check_handle_mutation
            self.check_handle_mutation(callee, args, span);
            return self.check_call_against_sig(&sig, args, span, None);
        }
        let law = self.table.laws.iter().any(|l| l == callee || l.rsplit("::").next() == Some(callee));
        let hint = law.then(|| format!("`{callee}` is a `law`: a specification checked by `sal test` / `sal emit lean`, never callable"));
        self.push(span, format!("unknown function or type `{callee}`"), hint);
        None
    }

    // @sace-calls record_instance
    // @sace-calls call_fn_value
    /// `receiver.method(args)`: an interface method, or a call through the `Fn`-typed field
    /// `method` of a (possibly generic) record, checked exactly like `(receiver.method)(args)`.
    pub fn check_method_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
    ) -> Option<TypeExpr> {
        let recv_ty = self.check_expr(receiver)?;
        if let TypeExpr::Named(iface_name) = &recv_ty
            && let Some(iface) = self.table.interfaces.get(iface_name)
        {
            if let Some(sig) = iface.methods.iter().find(|m| m.name == method).cloned() {
                return self.check_call_against_sig(&sig, args, span, None);
            }
            self.push(span, format!("interface `{iface_name}` has no method `{method}`"), None);
            return None;
        }
        let field_fn = self.table.record_instance(&recv_ty).and_then(|(_, fields)| {
            fields.into_iter().find(|f| f.name == method && matches!(f.ty, TypeExpr::Fn { .. })).map(|f| f.ty)
        });
        if let Some(ty) = field_fn {
            let field = Expr::FieldAccess { base: Box::new(receiver.clone()), field: method.to_string(), span };
            return self.call_fn_value(&field, &ty, args, span);
        }
        self.push(span, format!("cannot call method `{method}` on type `{recv_ty}`"), None);
        None
    }
}

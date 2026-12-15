//! Generic function calls and polymorphic built-ins: explicit type arguments, contextual
//! and argument-driven inference, and the `own` / `unbox` / `Option` / `Result` helpers.

use super::generics::Infer;
use super::traits::StructuralTrait;
use super::{FnChecker, table};
use crate::ast::{CallArg, Expr, FnSig, Param, ParamMode, Span, TypeExpr};
use crate::builtins::poly::is_rvalue_sink;

pub use crate::builtins::poly::POLY_BUILTINS;

// @sace-calls parsed_sig
/// The generic signature of a polymorphic built-in (`unwrapOrResult` is the `Result`
/// overload of `unwrapOr`), parsed once from the [`crate::builtins::poly`] table.
#[must_use]
pub fn poly_builtin_sig(name: &str) -> Option<FnSig> {
    crate::builtins::poly::parsed_sig(name)
}

impl<'a> FnChecker<'a> {
    /// Type of `expr` without committing diagnostics, moves or bindings (overload choice).
    pub(super) fn probe_type(&mut self, expr: &Expr) -> Option<TypeExpr> {
        if let Expr::Var(name, _) = expr
            && let Some(b) = self.locals.get(name)
        {
            return Some(b.ty.clone());
        }
        let (diags, moved, locals) = (self.diags.len(), self.moved_ids.clone(), self.locals.clone());
        let (next_id, diverged, borrows) = (self.next_binding_id, self.diverged_expr, self.slice_borrows.clone());
        let aliases = self.handle_aliases.clone();
        let ty = self.check_expr(expr);
        self.diags.truncate(diags);
        (self.moved_ids, self.locals, self.next_binding_id) = (moved, locals, next_id);
        (self.diverged_expr, self.slice_borrows, self.handle_aliases) = (diverged, borrows, aliases);
        ty
    }

    /// Starts inference for a generic callee: explicit type arguments are bound first, then
    /// `result` is unified with the contextual `expected` type. `None` for a non-generic callee.
    // @sace-calls unify
    pub(super) fn begin_inference(
        &mut self,
        callee: &str,
        params: &[String],
        type_args: &[TypeExpr],
        result: &TypeExpr,
        expected: Option<&TypeExpr>,
        span: Span,
    ) -> Option<Infer> {
        if params.is_empty() {
            if !type_args.is_empty() {
                self.push(span, format!("`{callee}` is not generic and takes no type arguments"), None);
            }
            return None;
        }
        let mut infer = Infer::new(params);
        if !type_args.is_empty() {
            if type_args.len() == params.len() {
                for (param, arg) in params.iter().zip(type_args) {
                    if self.table.is_valid_type(arg) {
                        infer.subst.insert(param.clone(), arg.clone());
                    } else {
                        let label = format!("unknown type argument `{arg}` for `{callee}`");
                        self.diags.push(table::unknown_type_diag(self.symbol, span, label, arg));
                    }
                }
                // Ill-formed explicit arguments are reported with the other instantiation
                // checks by `finish_inference`.
            } else {
                self.push(
                    span,
                    format!("`{callee}` expects {} type argument(s) `<{}>`, got {}", params.len(), params.join(", "), type_args.len()),
                    None,
                );
            }
        }
        if let Some(expected) = expected {
            let mut trial = infer.clone();
            if trial.unify(self.table, result, expected) {
                infer = trial;
            }
        }
        Some(infer)
    }

    /// The instantiated `result` type once every type parameter is bound; reports
    /// ambiguous parameters and instantiations with non-escaping borrowed views.
    // @sace-calls resolve
    // @sace-calls unbound
    pub(super) fn finish_inference(
        &mut self,
        callee: &str,
        infer: Option<&Infer>,
        result: &TypeExpr,
        span: Span,
    ) -> Option<TypeExpr> {
        let Some(infer) = infer else {
            return Some(result.clone());
        };
        let unbound = infer.unbound();
        if !unbound.is_empty() {
            let names: Vec<&str> = unbound.iter().map(|s| s.as_str()).collect();
            self.push(
                span,
                format!("cannot infer type parameter(s) `{}` of `{callee}`", names.join("`, `")),
                Some(format!("add a type annotation or explicit type arguments, e.g. `{callee}<...>(...)`")),
            );
            return None;
        }
        for (param, ty) in &infer.subst {
            if !self.table.type_may_escape(ty) {
                self.push(
                    span,
                    format!("type parameter `{param}` of `{callee}` cannot be instantiated with borrowed view `{ty}`"),
                    Some("generic code may store or return its values; pass an owned value instead".to_string()),
                );
            } else if let Some(why) = self.table.type_wf_violation(ty) {
                self.push(span, format!("invalid type argument `{ty}` for `{param}` of `{callee}`: {why}"), None);
            }
        }
        let resolved = infer.resolve(result)?;
        // Instantiated declarations obey their field rules (`Bag<AuthToken>` holds a
        // `List<AuthToken>`).
        if let Some(why) = self.table.type_wf_violation(&resolved) {
            self.push(span, format!("invalid instantiation `{resolved}` of `{callee}`: {why}"), None);
        }
        Some(resolved)
    }

    /// A call to `sig`, generic or not, with its inference state after the arguments.
    // @sace-calls begin_inference
    // @sace-calls check_call_against_sig
    // @sace-calls finish_inference
    // @sace-calls reject_linear_copyable
    pub(super) fn check_generic_call(
        &mut self,
        sig: &FnSig,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> (Option<TypeExpr>, Option<Infer>) {
        let mut infer = self.begin_inference(&sig.name, &sig.type_params, type_args, &sig.ret, expected, span);
        let _ = self.check_call_against_sig(sig, args, span, infer.as_mut());
        let ty = self.finish_inference(&sig.name, infer.as_ref(), &sig.ret, span);
        self.reject_linear_copyable(sig, infer.as_ref(), span);
        (ty, infer)
    }

    /// A declared generic function treats each type parameter held by a `read` or `edit`
    /// parameter as copyable (`SymbolTable::scoped_for_sig`): its body may copy, overwrite
    /// or drop such values. Instantiating one with a linear `must` type (a `must record`, a
    /// `FnOnce`) would duplicate or lose the value, as in `forge<a>(edit w: a) returns a`.
    // @sace-calls physically_contains
    fn reject_linear_copyable(&mut self, sig: &FnSig, infer: Option<&Infer>, span: Span) {
        let Some(infer) = infer.filter(|_| self.table.functions.get(&sig.name).is_some_and(|s| !s.type_params.is_empty())) else {
            return;
        };
        for param in &sig.type_params {
            let held = |p: &Param| p.mode != ParamMode::Take && self.table.physically_contains(&p.ty, param);
            if let Some(ty) = infer.subst.get(param)
                && sig.params.iter().any(held)
                && self.table.is_must_type(ty)
            {
                self.push(
                    span,
                    format!("type parameter `{param}` of `{}` cannot be the linear type `{ty}`: a `read` or `edit` parameter holds it, so the generic body may copy, overwrite or drop it", sig.name),
                    Some("pass linear values only through `take` parameters of a bare type parameter".to_string()),
                );
            }
        }
    }

    /// Per argument of a call to the declared function `callee`: why the argument escapes
    /// when its parameter's declared type mentions an opaque type parameter outside a direct
    /// `Fn` type (`x: a`, `xs: List<a>`). Generic code may store such a value anywhere, just
    /// like a borrowed view (`finish_inference`); a callback `f: Fn(a) returns b` is only called.
    // @sace-calls shadowed_callee
    pub(super) fn opaque_param_sites(&self, callee: &str, args: usize) -> Vec<Option<String>> {
        let local_fn = self.locals.get(callee).is_some_and(|b| matches!(b.ty, TypeExpr::Fn { .. }));
        let declared = self.shadowed_callee(callee).unwrap_or_else(|| callee.to_string());
        let sig = self.table.functions.get(&declared).filter(|s| !local_fn && !s.type_params.is_empty());
        let site = |p: &Param| {
            let opaque = !matches!(p.ty, TypeExpr::Fn { .. }) && p.ty.has_type_param();
            opaque.then(|| format!("is passed as opaque `{}: {}` to generic `{callee}`, which may store it", p.name, p.ty))
        };
        let sites = sig.map(|s| s.params.iter().map(site).collect::<Vec<_>>()).unwrap_or_default();
        sites.into_iter().chain(std::iter::repeat(None)).take(args).collect()
    }

    /// `asSlice([3, 65, 2])` borrows a temporary array whose untyped literals the targets
    /// lay out at their default `Int` / `Float` width, so the view's element type must be
    /// that default; a narrower element type needs a typed array (`let`) or typed literals.
    fn reject_untyped_slice_literal(&mut self, callee: &str, args: &[CallArg], infer: Option<&Infer>) {
        let Some((elements, span)) = args.first().filter(|_| callee == "asSlice").and_then(|a| match &a.expr {
            Expr::ArrayLit { elements, span, .. } => Some((elements, *span)),
            _ => None,
        }) else {
            return;
        };
        let Some(elem) = infer.and_then(|i| i.subst.get("a")) else { return };
        let default = ["Int", "Float"].into_iter().any(|d| self.table.types_equal(elem, &TypeExpr::named(d)));
        if !default && elements.iter().any(Expr::is_untyped_numeric) {
            self.push(
                span,
                format!("`asSlice` of an array literal with untyped numeric elements cannot view them as `{elem}`"),
                Some(format!("bind `let xs: Array<{elem}, N> = [...]` first, or write each element as `value as {elem}`")),
            );
        }
    }

    /// Rejects an instantiation that would silently drop a linear `must` value.
    fn reject_dropped_must(&mut self, callee: &str, infer: Option<&Infer>, params: &[&str], span: Span) {
        let Some(infer) = infer else { return };
        for param in params {
            if let Some(ty) = infer.subst.get(*param)
                && self.table.is_must_type(ty)
            {
                self.push(
                    span,
                    format!("`{callee}` would silently drop a linear `must` value of type `{ty}`"),
                    Some("`match` on the value and consume every linear payload explicitly".to_string()),
                );
            }
        }
    }

        /// Polymorphic built-ins; `None` when `callee` is not one.
    // @sace-calls poly_builtin_sig
    // @sace-calls probe_type
    // @sace-calls check_generic_call
    // @sace-calls reject_dropped_must
    // @sace-calls reject_untyped_slice_literal
    // @sace-calls structural_trait_violation
    pub(super) fn check_poly_builtin(
        &mut self,
        callee: &str,
        type_args: &[TypeExpr],
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<Option<TypeExpr>> {
        if !POLY_BUILTINS.contains(&callee) {
            return None;
        }
        let overload = match (callee, args.first()) {
            ("unwrapOr", Some(first)) => match self.probe_type(&first.expr) {
                Some(TypeExpr::Generic { name, .. }) if name == "Result" => "unwrapOrResult",
                _ => "unwrapOr",
            },
            _ => callee,
        };
        let mut sig = poly_builtin_sig(overload)?;
        sig.name = callee.to_string();
        // @sace-calls adjust_slice_sig
        self.adjust_slice_sig(&mut sig, args);
        // `secret` / `own` / `unbox` / `okOr` / `withContext` move their first operand when
        // written `take`; a linear operand must be.
        if is_rvalue_sink(callee)
            && let (Some(param), Some(arg)) = (sig.params.first_mut(), args.first())
            && arg.mode == ParamMode::Take
        {
            param.mode = ParamMode::Take;
        }
        let (ty, infer) = self.check_generic_call(&sig, type_args, args, span, expected);
        let dropped: &[&str] = match overload {
            "unwrapOr" => &["a"],
            "unwrapOrResult" => &["a", "e"],
            "okOr" => &["e"],
            "withContext" => &["e", "e2"],
            _ => &[],
        };
        self.reject_dropped_must(callee, infer.as_ref(), dropped, span);
        self.reject_untyped_slice_literal(callee, args, infer.as_ref());
        if callee == "hash"
            && let Some(arg_ty) = infer.as_ref().and_then(|i| i.subst.get("a"))
            && let Some(why) = self.table.structural_trait_violation(arg_ty, StructuralTrait::Hash)
        {
            self.push(span, format!("cannot `hash` a value of type `{arg_ty}`: {why}"), None);
        }
        Some(ty)
    }
}

//! Generic function calls and polymorphic built-ins: explicit type arguments, contextual
//! and argument-driven inference, and the `own` / `unbox` / `Option` / `Result` helpers.

use super::generics::Infer;
use super::traits::StructuralTrait;
use super::{FnChecker, table};
use crate::ast::{CallArg, Expr, FnSig, Item, Param, ParamMode, Span, TypeExpr};

/// Signatures of the pure (or `alloc`) polymorphic helpers, in SAL syntax.
const POLY_BUILTINS_SRC: &str = "
extern function secret<a>(value: a) returns Secret<a>
extern function own<a>(value: a) returns Own<a> effects [alloc]
extern function unbox<a>(box: Own<a>) returns a
extern function isSome<a>(opt: Option<a>) returns Bool
extern function isNone<a>(opt: Option<a>) returns Bool
extern function isOk<a, e>(res: Result<a, e>) returns Bool
extern function isErr<a, e>(res: Result<a, e>) returns Bool
extern function unwrapOr<a>(val: Option<a>, default: a) returns a
extern function unwrapOrResult<a, e>(val: Result<a, e>, default: a) returns a
extern function okOr<a, e>(opt: Option<a>, err: e) returns Result<a, e>
extern function withContext<a, e, e2>(res: Result<a, e>, newErr: e2) returns Result<a, e2>
extern function hash<a>(value: a) returns UInt64
extern function asEditSlice<a>(edit arr: Array<a, 1>) returns Slice<a>
extern function subSliceEdit<a>(edit s: Slice<a>, start: Int, stop: Int) returns Slice<a>
extern function sliceSet<a>(edit s: Slice<a>, index: Int, value: a) returns Unit
extern function asSlice<a>(arr: List<a>) returns Slice<a>
extern function subSlice<a>(s: Slice<a>, start: Int, stop: Int) returns Slice<a>
extern function sliceGet<a>(s: Slice<a>, index: Int) returns a
extern function sliceLength<a>(s: Slice<a>) returns Int
extern function asStrSlice(text: String) returns StrSlice
extern function strSubSlice(s: StrSlice, start: Int, stop: Int) returns StrSlice
extern function strSliceByteAt(s: StrSlice, index: Int) returns Int
extern function strSliceLength(s: StrSlice) returns Int
extern function strSliceEquals(a: StrSlice, b: StrSlice) returns Bool
";

/// Every polymorphic helper and borrowed-view builtin name a program may call.
pub const POLY_BUILTINS: [&str; 23] = [
    "secret", "asEditSlice", "subSliceEdit", "sliceSet",
    "own", "unbox", "isSome", "isNone", "isOk", "isErr", "unwrapOr", "okOr", "withContext", "hash",
    "asSlice", "subSlice", "sliceGet", "sliceLength", "asStrSlice", "strSubSlice", "strSliceByteAt",
    "strSliceLength", "strSliceEquals",
];

/// The generic signature of a polymorphic built-in (`unwrapOrResult` is the `Result`
/// overload of `unwrapOr`).
#[must_use]
pub fn poly_builtin_sig(name: &str) -> Option<FnSig> {
    if !POLY_BUILTINS.contains(&name) && name != "unwrapOrResult" {
        return None;
    }
    let module = crate::parser::parse_module(POLY_BUILTINS_SRC).ok()?;
    module.items.into_iter().find_map(|item| match item {
        Item::ExternFn(sig) if sig.name == name => Some(sig),
        _ => None,
    })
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
        (ty, infer)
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
        if matches!(callee, "secret" | "own" | "unbox" | "okOr" | "withContext")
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
        if callee == "hash"
            && let Some(arg_ty) = infer.as_ref().and_then(|i| i.subst.get("a"))
            && let Some(why) = self.table.structural_trait_violation(arg_ty, StructuralTrait::Hash)
        {
            self.push(span, format!("cannot `hash` a value of type `{arg_ty}`: {why}"), None);
        }
        Some(ty)
    }
}

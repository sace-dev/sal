//! Method call syntax (built-in type methods and type/same-namespace UFCS) with strict MVS safety.
//!
//! Resolution order for `receiver.method(args...)` where `receiver: T`:
//! 1. Interface method (when `T` is a declared interface)
//! 2. Record `Fn`-typed field call (`(receiver.method)(args...)`)
//! 3. Built-in type method (`crates/sal-core/src/builtins/methods.rs`)
//! 4. User / stdlib type-namespace UFCS (`N::method` when `T` is a record/choice/unit in `N`)
//! 5. Same-file / current-namespace UFCS (`caller_ns::method`, or root `method`) when parameter 0 matches `T`
//!
//! Parameter-0 mode safety is never relaxed: `edit` methods require a mutable place (`var` or
//! `edit` parameter), and `take` methods reject implicit moves so linear consumption stays explicit.

use super::FnChecker;
use super::builtins::builtin_fn_sig;
use super::generic_calls::poly_builtin_sig;
use super::generics::Infer;
use super::table::SymbolTable;
use crate::ast::{CallArg, EffectSet, Expr, FnSig, ParamMode, Span, TypeExpr, Visibility, qualify};
use crate::builtins::methods::{
    builtin_method_edits_receiver, builtin_method_return_type, lookup_builtin_method, ufcs_callee_name,
};

fn is_declared_nominal_type(table: &SymbolTable, ty: &TypeExpr) -> bool {
    let name = match ty {
        TypeExpr::Named(n) | TypeExpr::Generic { name: n, .. } => n.as_str(),
        _ => return false,
    };
    table.records.contains_key(name)
        || table.choices.contains_key(name)
        || table.units.contains_key(name)
}

fn param0_matches_receiver(table: &SymbolTable, sig: &FnSig, recv_ty: &TypeExpr) -> bool {
    let Some(param0) = sig.params.first() else {
        return false;
    };
    if sig.type_params.is_empty() {
        table.types_equal(&param0.ty, recv_ty)
    } else {
        Infer::new(&sig.type_params).unify(table, &param0.ty, recv_ty)
    }
}

/// Resolves a user/stdlib UFCS function for `receiver.method(...)`:
/// first in receiver type `T`'s declaring namespace (`N::method`), then in the caller's current
/// namespace (`caller_ns::method`, including `private` helpers), and finally root (`method`).
// @sace-calls is_declared_nominal_type
// @sace-calls ufcs_callee_name
// @sace-calls param0_matches_receiver
// @sace-calls qualify
#[must_use]
pub fn resolve_ufcs_sig(
    table: &SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
    caller_ns: &[String],
) -> Option<(String, FnSig)> {
    if is_declared_nominal_type(table, recv_ty)
        && let Some(callee) = ufcs_callee_name(recv_ty, method)
        && let Some(sig) = table.functions.get(&callee)
        && param0_matches_receiver(table, sig, recv_ty)
    {
        return Some((callee, sig.clone()));
    }
    let local_callee = qualify(caller_ns, method);
    if let Some(sig) = table.functions.get(&local_callee)
        && param0_matches_receiver(table, sig, recv_ty)
    {
        return Some((local_callee, sig.clone()));
    }
    if !caller_ns.is_empty()
        && let Some(sig) = table.functions.get(method)
        && param0_matches_receiver(table, sig, recv_ty)
    {
        return Some((method.to_string(), sig.clone()));
    }
    None
}

/// Callee name for a built-in or UFCS method (for target-compatibility analysis).
// @sace-calls lookup_builtin_method
// @sace-calls resolve_ufcs_sig
pub(crate) fn resolve_method_callee(
    table: &SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
    caller_ns: &[String],
) -> Option<String> {
    if let Some(builtin) = lookup_builtin_method(recv_ty, method) {
        return Some(builtin.to_string());
    }
    resolve_ufcs_sig(table, recv_ty, method, caller_ns).map(|(callee, _)| callee)
}

/// Return type of a built-in or UFCS method (for `value_type` / chained method typing).
// @sace-calls lookup_builtin_method
// @sace-calls builtin_method_return_type
// @sace-calls resolve_ufcs_sig
pub(super) fn method_result_type(
    table: &SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
    caller_ns: &[String],
) -> Option<TypeExpr> {
    if let Some(builtin) = lookup_builtin_method(recv_ty, method) {
        return builtin_method_return_type(recv_ty, builtin);
    }
    resolve_ufcs_sig(table, recv_ty, method, caller_ns).map(|(_, sig)| sig.ret)
}

/// Effects of a built-in or UFCS method (for closure secret-taint checking).
// @sace-calls lookup_builtin_method
// @sace-calls poly_builtin_sig
// @sace-calls builtin_fn_sig
// @sace-calls resolve_ufcs_sig
pub(super) fn method_effects(
    table: &SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
    caller_ns: &[String],
) -> Option<EffectSet> {
    if let Some(builtin) = lookup_builtin_method(recv_ty, method) {
        return poly_builtin_sig(builtin)
            .or_else(|| builtin_fn_sig(builtin))
            .map(|sig| sig.effects);
    }
    resolve_ufcs_sig(table, recv_ty, method, caller_ns).map(|(_, sig)| sig.effects)
}

/// Parameter-0 mode of a built-in or UFCS method (for closure taint edit-sink checking).
// @sace-calls lookup_builtin_method
// @sace-calls builtin_method_edits_receiver
// @sace-calls resolve_ufcs_sig
pub(super) fn method_receiver_mode(
    table: &SymbolTable,
    recv_ty: &TypeExpr,
    method: &str,
    caller_ns: &[String],
) -> ParamMode {
    if let Some(builtin) = lookup_builtin_method(recv_ty, method) {
        return if builtin_method_edits_receiver(builtin) { ParamMode::Edit } else { ParamMode::Read };
    }
    resolve_ufcs_sig(table, recv_ty, method, caller_ns)
        .and_then(|(_, sig)| sig.params.first().map(|p| p.mode))
        .unwrap_or(ParamMode::Read)
}

impl FnChecker<'_> {
    fn receiver_is_mutable_place(&self, receiver: &Expr) -> bool {
        let root = receiver.array_place().0.root_var();
        root.and_then(|name| self.locals.get(name)).is_some_and(|b| b.mutable)
    }

    fn check_args_after_error(&mut self, args: &[CallArg]) {
        for arg in args {
            let _ = self.check_expr(&arg.expr);
        }
    }

    // @sace-calls receiver_is_mutable_place
    // @sace-calls check_args_after_error
    fn desugar_method_call(
        &mut self,
        target: (&str, &str, ParamMode),
        receiver: &Expr,
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        let (callee, method, param0_mode) = target;
        match param0_mode {
            ParamMode::Take => {
                self.push(
                    span,
                    format!("method `{method}` consumes its receiver; write `{callee}(take ...)` explicitly"),
                    Some(format!("explicitly transfer ownership with `{callee}(take ...)`")),
                );
                self.check_args_after_error(args);
                return None;
            }
            ParamMode::Edit if !self.receiver_is_mutable_place(receiver) => {
                self.push(
                    receiver.span(),
                    format!("cannot call mutating method `{method}` on immutable value; declare it `var` or `edit`"),
                    Some("declare the binding with `var` or receive it as an `edit` parameter".to_string()),
                );
                self.check_args_after_error(args);
                return None;
            }
            ParamMode::Edit | ParamMode::Read => {}
        }
        let mut full_args = Vec::with_capacity(args.len() + 1);
        full_args.push(CallArg {
            mode: param0_mode,
            name: None,
            expr: receiver.clone(),
            span: receiver.span(),
        });
        full_args.extend(args.iter().cloned());
        self.check_call(callee, &[], &full_args, span, expected)
    }

    /// Typechecks `receiver.method(args...)` across interfaces, `Fn` record fields, built-ins, and UFCS.
    // @sace-calls value_type
    // @sace-calls probe_type
    // @sace-calls lookup_builtin_method
    // @sace-calls builtin_method_edits_receiver
    // @sace-calls resolve_ufcs_sig
    // @sace-calls desugar_method_call
    pub(super) fn check_method_call_impl(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        let Some(recv_ty) = self.value_type(receiver).or_else(|| self.probe_type(receiver)) else {
            let _ = self.check_expr(receiver);
            return None;
        };
        if let TypeExpr::Named(iface_name) = &recv_ty
            && let Some(iface) = self.table.interfaces.get(iface_name).cloned()
        {
            let _ = self.check_expr(receiver)?;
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
            let _ = self.check_expr(receiver)?;
            let field = Expr::FieldAccess { base: Box::new(receiver.clone()), field: method.to_string(), span };
            return self.call_fn_value(&field, &ty, args, span);
        }
        if let Some(builtin) = lookup_builtin_method(&recv_ty, method) {
            let mode = if builtin_method_edits_receiver(builtin) { ParamMode::Edit } else { ParamMode::Read };
            return self.desugar_method_call((builtin, method, mode), receiver, args, span, expected);
        }
        if let Some((callee, sig)) = resolve_ufcs_sig(self.table, &recv_ty, method, &self.sig.namespace) {
            if sig.visibility == Visibility::Private && !self.sig.namespace.starts_with(&sig.namespace) {
                let ns = sig.namespace.join(".");
                self.push(
                    span,
                    format!("method `{callee}` is private to namespace `{ns}`"),
                    Some(format!("mark `{callee}` `public` or call it from inside `namespace {ns}`")),
                );
                return None;
            }
            let mode = sig.params.first().map_or(ParamMode::Read, |p| p.mode);
            return self.desugar_method_call((&callee, method, mode), receiver, args, span, expected);
        }
        let _ = self.check_expr(receiver);
        self.push(span, format!("cannot call method `{method}` on type `{recv_ty}`"), None);
        None
    }
}

//! Direct higher-order specialization (Mode A): zero `choice`, zero heap, zero dispatch.
//!
//! A call `ho(..., cb, ...)` whose `Fn` argument is statically known (a closure literal, a
//! top-level function name, or a closure already bound statically in the caller) calls a
//! specialization `__sal_ho_<n>` of `ho` in which that `Fn` parameter is replaced by the
//! closure's captures, each passed in its capture mode, so an `edit` capture is updated in
//! place in the caller. Inside the specialization, `cb(args...)` is the static call
//! `__sal_closure_<k>(<captures...>, args...)`, passing `cb` on to another higher-order call
//! specializes that callee in turn, and any other use of `cb` falls back to its
//! defunctionalized value. Specializations are memoized by callee, type arguments and bound
//! closures, so (mutually) recursive higher-order functions terminate.

use super::calls::with_expr;
use super::closures::{Bound, Lifted, fn_type, is_template};
use super::expr::{FnCx, Typed};
use super::infer::Infer;
use super::mangle::{instance_name, mangle_type};
use super::stmt::reserved_locals;
use super::{Mono, MonoError, MonoResult, Work};
use sal_core::ast::{CallArg, Expr, FnDecl, Param, ParamMode, Span, TypeExpr};
use std::collections::BTreeMap;
use std::fmt::Write as _;

impl Mono {
    /// The lifted form of the top-level function `name` used as a `Fn` value; `None` when
    /// `name` is not a function. A non-generic higher-order function used as a value is its one
    /// dynamic instance (its `Fn` parameters defunctionalized).
    // @sace-calls fn_type
    // @sace-calls is_template
    // @sace-calls mangle_type
    // @sace-calls template_instance
    pub(crate) fn fn_lifted(&mut self, name: &str) -> MonoResult<Option<Lifted>> {
        let Some(sig) = self.table.functions.get(name).cloned() else {
            return Ok(None);
        };
        if !sig.type_params.is_empty() {
            return Err(MonoError::ty(name, "a generic function cannot be used as a `Fn` value before it is instantiated"));
        }
        if self.fns.get(name).is_some_and(is_template) {
            self.template_instance(name)?;
        }
        let id = format!("F{}", mangle_type(&TypeExpr::named(name)));
        let sig = fn_type(&sig.params, &sig.ret, &sig.effects, false);
        Ok(Some(Lifted { id, target: name.to_string(), sig, captures: Vec::new() }))
    }

    /// Queues the one non-specialized instance of the non-generic higher-order function
    /// `callee`, called with dynamic `Fn` values (it keeps its name).
    // @sace-calls push_work
    // @sace-calls register
    fn template_instance(&mut self, callee: &str) -> MonoResult<()> {
        if self.register(callee)? {
            self.push_work(Work::Fn { source: callee.to_string(), args: Vec::new(), name: callee.to_string() });
        }
        Ok(())
    }

    /// The specialization of `decl` at type arguments `targs` with the `Fn` parameters at the
    /// indices of `statics` bound to those closures (memoized). Its effects include every bound
    /// closure's, since it calls them directly.
    // @sace-calls hygienic
    // @sace-calls instance_name
    // @sace-calls push_work
    // @sace-calls register
    // @sace-calls reserved_locals
    fn spec_instance(&mut self, decl: &FnDecl, targs: &[TypeExpr], subst: BTreeMap<String, TypeExpr>, statics: &BTreeMap<usize, Bound>) -> MonoResult<String> {
        let mut key = instance_name(&decl.sig.name, targs);
        for (i, bound) in statics {
            let _ = write!(key, "|{i}:{}", bound.lifted.id);
        }
        if let Some(name) = self.closures.specs.get(&key) {
            return Ok(name.clone());
        }
        let name = self.hygienic(format!("__sal_ho_{}", self.closures.specs.len()));
        self.register(&name)?;
        self.closures.specs.insert(key, name.clone());
        let reserved = reserved_locals(decl);
        let mut params = Vec::with_capacity(decl.sig.params.len());
        let mut known = BTreeMap::new();
        for (i, param) in decl.sig.params.iter().enumerate() {
            let Some(bound) = statics.get(&i) else {
                params.push(param.clone());
                continue;
            };
            let mut args = Vec::with_capacity(bound.lifted.captures.len());
            for (j, cap) in bound.lifted.captures.iter().enumerate() {
                let mut local = format!("__sal_k{i}_{j}");
                while reserved.contains(&local) {
                    local.push('k');
                }
                params.push(Param { mode: cap.mode, name: local.clone(), ty: cap.ty.clone(), default: None, span: param.span });
                args.push(local);
            }
            known.insert(param.name.clone(), Bound { lifted: bound.lifted.clone(), args });
        }
        let mut out = decl.clone();
        out.sig.name.clone_from(&name);
        out.sig.namespace = Vec::new();
        out.sig.params = params;
        for bound in statics.values() {
            if let TypeExpr::Fn { effects, .. } = &bound.lifted.sig {
                out.sig.effects.effects.extend(effects.effects.iter().cloned());
            }
        }
        self.push_work(Work::Body { decl: Box::new(out), subst, known });
        Ok(name)
    }
}

/// A local passed by `edit` that another argument of the same call also names (two closures
/// capturing it, or a capture next to an explicit argument): backends with exclusive `edit`
/// access (Swift `inout`, Rust `&mut`) reject such overlapping arguments. Reported by the
/// user-facing name: `labels[i]` is the capture argument `i` passes, when it is not synthesized.
pub(crate) fn aliased_edit(args: &[CallArg], labels: &[Option<String>]) -> Option<String> {
    args.iter().enumerate().find_map(|(i, a)| {
        let root = a.expr.root_var().filter(|_| a.mode == ParamMode::Edit)?;
        let clash = args.iter().enumerate().any(|(j, b)| j != i && b.expr.root_var() == Some(root));
        let label = labels.get(i).cloned().flatten().filter(|l| !l.starts_with("__sal_"));
        clash.then(|| label.unwrap_or_else(|| root.to_string()))
    })
}

impl FnCx<'_> {
    /// A statically known `Fn` argument: a closure literal (lifted here), a statically bound
    /// closure, or a top-level function name; `None` for a dynamic `Fn` value.
    // @sace-calls fn_lifted
    // @sace-calls known_bound
    // @sace-calls lift
    // @sace-calls local
    fn static_arg(&mut self, e: &Expr) -> MonoResult<Option<Bound>> {
        match e {
            Expr::Closure { params, ret_type, effects, body, span } => self.lift(params, ret_type, effects, body, *span).map(Some),
            Expr::Var(name, _) if self.known_bound(name).is_some() => Ok(self.known_bound(name)),
            Expr::Var(name, _) if self.local(name).is_none() => {
                Ok(self.m.fn_lifted(name)?.map(|lifted| Bound { lifted, args: Vec::new() }))
            }
            _ => Ok(None),
        }
    }

    /// A call of a higher-order function: specialized when a `Fn` argument is statically
    /// known, else `None` (the ordinary call path, with defunctionalized `Fn` values).
    // @sace-calls apply
    // @sace-calls args
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls instantiate
    // @sace-calls is_template
    // @sace-calls over
    // @sace-calls spec_instance
    // @sace-calls static_arg
    // @sace-calls sub
    // @sace-calls template_instance
    // @sace-calls unify_with
    // @sace-calls with_expr
    // @sace-calls aliased_edit
    pub(crate) fn ho_call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        let Some(decl) = self.m.fns.get(callee).filter(|d| is_template(d)).cloned() else {
            return Ok(None);
        };
        let mut statics = BTreeMap::new();
        for (i, (param, arg)) in decl.sig.params.iter().zip(args).enumerate() {
            if matches!(param.ty, TypeExpr::Fn { .. })
                && let Some(bound) = self.static_arg(&arg.expr)?
            {
                statics.insert(i, bound);
            }
        }
        if statics.is_empty() {
            if decl.sig.type_params.is_empty() {
                self.m.template_instance(callee)?;
            }
            return Ok(None);
        }
        let mut infer = Infer::over(&decl.sig.type_params);
        for (param, arg) in decl.sig.type_params.iter().zip(type_args) {
            infer.bind(param, self.sub(arg));
        }
        if let Some(exp) = exp {
            let mut trial = infer.clone();
            if trial.unify_with(&self.m.table, &decl.sig.ret, exp) {
                infer = trial;
            }
        }
        let mut typed = BTreeMap::new();
        for (i, (param, arg)) in decl.sig.params.iter().zip(args).enumerate() {
            if let Some(bound) = statics.get(&i) {
                if !infer.unify_with(&self.m.table, &param.ty, &bound.lifted.sig) {
                    return Err(self.err(format!("argument {i} of type `{}` does not match `{}`", bound.lifted.sig, param.ty)));
                }
                continue;
            }
            let expected = infer.instantiate(&param.ty);
            let (x, actual) = self.expr(&arg.expr, expected.as_ref())?;
            if expected.is_none() && !infer.unify_with(&self.m.table, &param.ty, &actual) {
                return Err(self.err(format!("argument {i} of type `{actual}` does not match `{}`", param.ty)));
            }
            typed.insert(i, with_expr(arg, x));
        }
        let targs = infer.args(&self.symbol)?;
        let ret = infer.apply(&self.symbol, &decl.sig.ret)?;
        let subst = decl.sig.type_params.iter().cloned().zip(targs.iter().cloned()).collect();
        let name = self.m.spec_instance(&decl, &targs, subst, &statics)?;
        let mut out = Vec::with_capacity(args.len());
        let mut labels = Vec::with_capacity(args.len());
        for i in 0..args.len() {
            let Some(bound) = statics.get(&i) else {
                out.extend(typed.remove(&i));
                labels.resize(out.len(), None);
                continue;
            };
            for (cap, local) in bound.lifted.captures.iter().zip(&bound.args) {
                let x = Expr::Var(local.clone(), span);
                out.push(CallArg { mode: cap.mode, name: None, expr: x, span });
                labels.push(Some(cap.name.clone()));
            }
        }
        if let Some(root) = aliased_edit(&out, &labels) {
            return Err(self.err(format!("`{root}` is captured by `edit` and also passed in another argument of `{callee}`")));
        }
        Ok(Some((Expr::Call { callee: name, args: out, span, type_args: Vec::new() }, ret)))
    }
}

//! Closure conversion by lambda lifting, shared by both closure lowering modes.
//!
//! Every closure literal is lifted to a top-level function `__sal_closure_<n>` whose leading
//! parameters are its captures, passed in their capture mode (`read` / `edit` / `take`, see
//! `captures`), followed by the literal's own parameters; the body is kept verbatim, because
//! each capture parameter has the captured local's name. The lifted function's body is
//! rewritten like any other (queued as [`Work::Body`] under the enclosing substitution), so
//! closures nested in closures and closures in generic instances lift the same way.
//!
//! A lifted closure (or a top-level function named as a value) is then either called
//! statically (`closures_spec`: higher-order specialization; `closures_let`: a `let`-bound or
//! immediately invoked literal; no `choice` at all) or becomes a variant of its `Fn` type's
//! defunctionalized choice (`closures_defunc`).

use super::captures::captures;
use super::closures_defunc::Family;
use super::closures_spec::aliased_edit;
use super::expr::{FnCx, Typed};
use super::mangle::canon;
use super::stmt::reserved_body;
use super::{MonoResult, Work};
use sal_core::ast::{
    CallArg, EffectSet, Expr, FnDecl, FnParamType, FnSig, Param, ParamMode, Span, Stmt, TypeExpr, Visibility,
};
use std::collections::BTreeMap;

/// One captured local of a lifted closure: a leading parameter of its lifted function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Capture {
    pub(crate) name: String,
    pub(crate) mode: ParamMode,
    /// Concrete source type of the captured local.
    pub(crate) ty: TypeExpr,
}

/// A closure literal or a top-level function, lifted to the top-level function `target`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Lifted {
    /// Variant spelling: `C<n>` for closure literal `n`, `F<mangled name>` for a function.
    pub(crate) id: String,
    pub(crate) target: String,
    /// The concrete source `Fn` type the literal / function is declared with.
    pub(crate) sig: TypeExpr,
    pub(crate) captures: Vec<Capture>,
}

/// A statically known closure bound to a name: its lifted form and, per capture, the local of
/// the current function that holds the captured value.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct Bound {
    pub(crate) lifted: Lifted,
    pub(crate) args: Vec<String>,
}

/// Whole-module closure state.
#[derive(Debug, Default)]
pub(crate) struct Closures {
    /// Closure literals lifted so far (the next `__sal_closure_<n>`).
    pub(crate) next: u32,
    /// Higher-order specializations: `(callee, type arguments, bound closures)` key to name.
    pub(crate) specs: BTreeMap<String, String>,
    /// Defunctionalized `Fn` types by choice name.
    pub(crate) families: BTreeMap<String, Family>,
}

/// The source `Fn` type of a declared parameter list, result and effects; `once` for a
/// single-use `FnOnce` (a closure with a `take` capture).
// @sace-calls canon
pub(crate) fn fn_type(params: &[Param], ret: &TypeExpr, effects: &EffectSet, once: bool) -> TypeExpr {
    canon(&TypeExpr::Fn {
        params: params.iter().map(|p| FnParamType { mode: p.mode, name: None, ty: p.ty.clone() }).collect(),
        ret: Box::new(ret.clone()),
        effects: Box::new(effects.clone()),
        once, contracts: Box::default() })
}

/// True for a function taking a `Fn` parameter: like a generic function it is emitted only
/// per call site (specialized for static closures, or once for dynamic `Fn` values).
pub(crate) fn is_template(decl: &FnDecl) -> bool {
    decl.sig.params.iter().any(|p| matches!(p.ty, TypeExpr::Fn { .. }))
}

impl FnCx<'_> {
    /// A closure literal in value position (a defunctionalized variant), or an indirect call;
    /// an immediately invoked closure literal is called statically.
    // @sace-calls call
    // @sace-calls call_dynamic
    // @sace-calls call_known
    // @sace-calls lift
    // @sace-calls value_of
    pub(crate) fn closure_expr(&mut self, e: &Expr, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        match e {
            Expr::Closure { params, ret_type, effects, body, span } => {
                let bound = self.lift(params, ret_type, effects, body, *span)?;
                self.value_of(&bound.lifted, &bound.args, exp, *span)
            }
            Expr::CallExpr { callee, args, span } => match callee.as_ref() {
                Expr::Var(name, _) => self.call(name, &[], args, *span, exp),
                Expr::Closure { params, ret_type, effects, body, span: at } => {
                    let bound = self.lift(params, ret_type, effects, body, *at)?;
                    self.call_known(&bound, args, *span)
                }
                other => {
                    let (f, ty) = self.expr(other, None)?;
                    self.call_dynamic(f, &ty, args, *span)
                }
            },
            _ => Err(self.err("expected a closure or an indirect call")),
        }
    }

    /// Lifts one closure literal: captures analysed against the current scope (a linear `must`
    /// value is always moved in, as the checker does), and the lifted function queued for
    /// rewriting under the enclosing type substitution. A captured known closure is flattened:
    /// its captures become this closure's (`__sal_n<i>_<j>`) and the lifted body still calls
    /// it statically. Returns the lifted closure with the current locals holding its captures.
    // @sace-calls captures
    // @sace-calls fn_type
    // @sace-calls hygienic
    // @sace-calls known_bound
    // @sace-calls local
    // @sace-calls push_work
    // @sace-calls register
    // @sace-calls reserved_body
    pub(crate) fn lift(&mut self, params: &[Param], ret: &TypeExpr, effects: &EffectSet, body: &[Stmt], span: Span) -> MonoResult<Bound> {
        let names: Vec<String> = params.iter().map(|p| p.name.clone()).collect();
        let uses = captures(&names, body, &|n| self.local(n).is_some() || self.known_bound(n).is_some());
        let reserved = reserved_body(params, body);
        let (mut caps, mut args, mut known) = (Vec::with_capacity(uses.len()), Vec::with_capacity(uses.len()), BTreeMap::new());
        for (i, u) in uses.into_iter().enumerate() {
            if let Some(bound) = self.known_bound(&u.name) {
                let mut inner = Vec::with_capacity(bound.args.len());
                for (j, (c, a)) in bound.lifted.captures.iter().zip(&bound.args).enumerate() {
                    let mut local = format!("__sal_n{i}_{j}");
                    while reserved.contains(&local) {
                        local.push('n');
                    }
                    caps.push(Capture { name: local.clone(), mode: c.mode, ty: c.ty.clone() });
                    args.push(a.clone());
                    inner.push(local);
                }
                known.insert(u.name, Bound { lifted: bound.lifted, args: inner });
                continue;
            }
            // @sace-calls local_binding
            let (emitted, ty) = self.local_binding(&u.name).ok_or_else(|| self.err(format!("unknown capture `{}`", u.name)))?;
            let mode = if self.m.table.is_must_type(&ty) { ParamMode::Take } else { u.mode };
            args.push(emitted);
            caps.push(Capture { name: u.name, mode, ty });
        }
        let id = self.m.closures.next;
        self.m.closures.next += 1;
        let target = self.m.hygienic(format!("__sal_closure_{id}"));
        self.m.register(&target)?;
        let once = caps.iter().any(|c| c.mode == ParamMode::Take);
        let sig = self.sub(&fn_type(params, ret, effects, once));
        let mut lifted_params: Vec<Param> =
            caps.iter().map(|c| Param { mode: c.mode, name: c.name.clone(), ty: c.ty.clone(), default: None, span }).collect();
        lifted_params.extend(params.iter().cloned());
        let decl = FnDecl {
            sig: FnSig {
                name: target.clone(),
                is_unsafe: false,
                is_ghost: false, gpu_stage: None, link_name: None,
                type_params: Vec::new(),
                params: lifted_params,
                ret: ret.clone(),
                effects: effects.clone(),
                namespace: Vec::new(),
                visibility: Visibility::Public,
                span,
            },
            export_name: None, contracts: Vec::new(),
            body: body.to_vec(),
            target_overrides: Vec::new(),
        };
        self.m.push_work(Work::Body { decl: Box::new(decl), subst: self.subst.clone(), known });
        Ok(Bound { lifted: Lifted { id: format!("C{id}"), target, sig, captures: caps }, args })
    }

    /// `callee(args)` where `callee` is a known closure, a `Fn`-typed local or a higher-order
    /// function; `None` for every other callee.
    // @sace-calls call_dynamic
    // @sace-calls call_known
    // @sace-calls ho_call
    // @sace-calls known_bound
    // @sace-calls local_binding
    pub(crate) fn closure_call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        if let Some(bound) = self.known_bound(callee) {
            return self.call_known(&bound, args, span).map(Some);
        }
        // Call the emitted local: a `let` shadowing after a `defer` is alpha-renamed (`__sal_vN`).
        match self.local_binding(callee) {
            Some((emitted, ty @ TypeExpr::Fn { .. })) => self.call_dynamic(Expr::Var(emitted, span), &ty, args, span).map(Some),
            Some(_) => Ok(None),
            None => self.ho_call(callee, type_args, args, span, exp),
        }
    }

    /// A direct static call of a known closure: its captures, then the arguments.
    // @sace-calls aliased_edit
    // @sace-calls canon
    // @sace-calls sig_args
    fn call_known(&mut self, bound: &Bound, args: &[CallArg], span: Span) -> MonoResult<Typed> {
        let TypeExpr::Fn { params, ret, .. } = &bound.lifted.sig else {
            return Err(self.err(format!("`{}` is not a function type", bound.lifted.sig)));
        };
        let tys: Vec<TypeExpr> = params.iter().map(|p| p.ty.clone()).collect();
        let mut out: Vec<CallArg> = bound
            .lifted
            .captures
            .iter()
            .zip(&bound.args)
            .map(|(c, a)| CallArg { mode: c.mode, name: None, expr: Expr::Var(a.clone(), span), span })
            .collect();
        out.extend(self.sig_args(args, &tys)?);
        let labels: Vec<Option<String>> = bound.lifted.captures.iter().map(|c| Some(c.name.clone())).collect();
        if let Some(root) = aliased_edit(&out, &labels) {
            return Err(self.err(format!("`{root}` is captured by `edit` and also passed in another argument of the closure call")));
        }
        Ok((Expr::Call { callee: bound.lifted.target.clone(), args: out, span, type_args: Vec::new() }, canon(ret)))
    }

    /// A dynamic call of the `Fn` value `callee`: `__sal_apply_<S>(callee, args...)`. A
    /// single-use `FnOnce` local is consumed by its call, so it goes to the moving dispatcher
    /// `__sal_apply_once_<S>(take callee, args...)` and its payload is never copied.
    // @sace-calls canon
    // @sace-calls fn_apply
    // @sace-calls sig_args
    pub(crate) fn call_dynamic(&mut self, callee: Expr, ty: &TypeExpr, args: &[CallArg], span: Span) -> MonoResult<Typed> {
        let TypeExpr::Fn { params, ret, once, .. } = ty else {
            return Err(self.err(format!("a value of type `{ty}` is not callable")));
        };
        let once = *once && matches!(callee, Expr::Var(..));
        let tys: Vec<TypeExpr> = params.iter().map(|p| p.ty.clone()).collect();
        let apply = self.m.fn_apply(ty, once)?;
        let mode = if once { ParamMode::Take } else { ParamMode::Read };
        let mut out = vec![CallArg { mode, name: None, expr: callee, span }];
        out.extend(self.sig_args(args, &tys)?);
        Ok((Expr::Call { callee: apply, args: out, span, type_args: Vec::new() }, canon(ret)))
    }

        /// `receiver.name(args)`: built-in method, type-namespace UFCS function, or `Fn`-typed record
    /// field.
    // @sace-calls try_lower_method_call
    // @sace-calls expr
    // @sace-calls field_call
    // @sace-calls try_lower_method_for_ty
    // @sace-calls err
    pub(crate) fn member_call(
        &mut self,
        receiver: &Expr,
        method: &str,
        args: &[CallArg],
        span: Span,
        exp: Option<&TypeExpr>,
    ) -> MonoResult<Typed> {
        if let Some(out) = self.try_lower_method_call(receiver, method, args, span, exp)? {
            return Ok(out);
        }
        let (r, rt) = self.expr(receiver, None)?;
        if let Some(out) = self.field_call(&r, &rt, method, args, span)? {
            return Ok(out);
        }
        if let Some(out) = self.try_lower_method_for_ty(&rt, receiver, method, args, span, exp)? {
            return Ok(out);
        }
        Err(self.err(format!("no method `{method}` on `{rt}`")))
    }

    /// `receiver.field(args)` through a `Fn`-typed record field; `None` for other methods.
    // @sace-calls call_dynamic
    // @sace-calls canon
    fn field_call(&mut self, receiver: &Expr, rt: &TypeExpr, field: &str, args: &[CallArg], span: Span) -> MonoResult<Option<Typed>> {
        let Some(ty) = self.m.table.record_instance(rt).and_then(|(_, fs)| fs.into_iter().find(|f| f.name == field)).map(|f| canon(&f.ty)) else {
            return Ok(None);
        };
        if !matches!(ty, TypeExpr::Fn { .. }) {
            return Ok(None);
        }
        let callee = Expr::FieldAccess { base: Box::new(receiver.clone()), field: field.to_string(), span };
        self.call_dynamic(callee, &ty, args, span).map(Some)
    }

    /// A name that is no local, variant or `Unit`: a known closure or a top-level function used
    /// as a first-class `Fn` value.
    // @sace-calls fn_lifted
    // @sace-calls known_bound
    // @sace-calls value_of
    pub(crate) fn closure_var(&mut self, name: &str, span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        if let Some(bound) = self.known_bound(name) {
            return self.value_of(&bound.lifted, &bound.args, exp, span);
        }
        match self.m.fn_lifted(name)? {
            Some(lifted) => self.value_of(&lifted, &[], exp, span),
            None => Err(self.err(format!("unknown identifier `{name}`"))),
        }
    }
}

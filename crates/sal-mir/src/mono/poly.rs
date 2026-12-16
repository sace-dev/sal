//! Built-in polymorphism: `Some` / `None` / `Ok` / `Err` constructors, `try`, the
//! `Option` / `Result` helpers (desugared into expression-valued `match`es that evaluate
//! every operand exactly once, left to right), `own` / `unbox`, `hash` and borrowed views.

use super::build::{arm, boolean, call, ctor1, let_, match_expr, value, var, variant};
use super::calls::with_expr;
use super::expr::{FnCx, Typed};
use super::infer::{diverges, option_payload, result_payloads};
use super::mangle::canon;
use super::MonoResult;
use sal_core::ast::{CallArg, Expr, ParamMode, Pattern, Span, Stmt, TypeExpr, UnaryOp};

// @sace-calls canon
fn generic(name: &str, args: Vec<TypeExpr>) -> TypeExpr {
    canon(&TypeExpr::Generic { name: name.to_string(), args })
}

// @sace-calls named
fn int() -> TypeExpr {
    TypeExpr::named("Int")
}

/// Literals and variables: evaluating them can neither trap nor have effects.
fn is_trivial(expr: &Expr) -> bool {
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) => true,
        Expr::Unary { op: UnaryOp::Neg, expr, .. } => matches!(expr.as_ref(), Expr::IntLit(..) | Expr::FloatLit(..)),
        _ => false,
    }
}

impl FnCx<'_> {
    /// `[let __sal_vN: T = operand]` when the operand is not trivial, so an arm that does not
    /// use it still evaluates it (exactly once, after the scrutinee).
    // @sace-calls fresh
    // @sace-calls is_trivial
    // @sace-calls let_
    // @sace-calls lower_ty
    // @sace-calls new
    fn evaluate(&mut self, operand: &Expr, ty: &TypeExpr) -> MonoResult<Vec<Stmt>> {
        if is_trivial(operand) {
            return Ok(Vec::new());
        }
        let name = self.fresh();
        let lowered = self.m.lower_ty(ty)?;
        Ok(vec![let_(&name, Some(lowered), operand.clone())])
    }

    /// A pattern for source variant `variant` of `scr` binding `bindings`.
    // @sace-calls variant
    // @sace-calls variant_target
    fn pat(&mut self, scr: &TypeExpr, name: &str, bindings: &[&str]) -> MonoResult<Pattern> {
        let target = self.m.variant_target(scr, name)?;
        Ok(variant(&target, bindings.iter().map(|b| (*b).to_string()).collect()))
    }

        /// `Some(x)` / `None` / `Ok(x)` / `Err(x)`; `None` when `callee` is none of them.
    // @sace-calls ctor_of
    // @sace-calls diverges
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls generic
    // @sace-calls guard_refined_arg
    // @sace-calls option_payload
    // @sace-calls result_payloads
    // @sace-calls var
    // @sace-calls variant_target
    pub(crate) fn variant_call(&mut self, callee: &str, args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        match (callee, args) {
            ("None", []) => {
                let payload = option_payload(exp).ok_or_else(|| self.err("`None` needs an expected `Option<T>` type"))?;
                let ty = generic("Option", vec![payload]);
                let target = self.m.variant_target(&ty, "None")?;
                Ok(Some((var(&target), ty)))
            }
            ("Some", [arg]) => {
                let hint = option_payload(exp);
                let (x, xt) = self.expr(&arg.expr, hint.as_ref())?;
                let payload = match &hint {
                    Some(h) if diverges(&xt) || self.m.table.types_equal(&xt, h) => h.clone(),
                    _ => xt.clone(),
                };
                let x = self.guard_refined_arg(x, &xt, &payload, arg.span);
                self.ctor_of(generic("Option", vec![payload]), "Some", "value", arg, x, span).map(Some)
            }
            ("Ok", []) => {
                let (ok, err) = result_payloads(exp).filter(|(ok, _)| *ok == TypeExpr::unit())
                    .ok_or_else(|| self.err("`Ok()` requires an expected `Result<Unit, E>`"))?;
                let ty = generic("Result", vec![ok, err]);
                let target = self.m.variant_target(&ty, "Ok")?;
                // A source binding named Unit must not capture this synthesized payload.
                Ok(Some((ctor1(&target, "value", ParamMode::Read, var("$unit"), span), ty)))
            }
            ("Ok" | "Err", [arg]) => {
                let (ok, err) = result_payloads(exp)
                    .ok_or_else(|| self.err(format!("`{callee}` needs an expected `Result<T, E>` type")))?;
                let (field, hint) = if callee == "Ok" { ("value", ok.clone()) } else { ("error", err.clone()) };
                let (x, xt) = self.expr(&arg.expr, Some(&hint))?;
                let x = self.guard_refined_arg(x, &xt, &hint, arg.span);
                self.ctor_of(generic("Result", vec![ok, err]), callee, field, arg, x, span).map(Some)
            }
            _ => Ok(None),
        }
    }

    /// The one-field constructor of variant `source` of `ty`.
    // @sace-calls ctor1
    // @sace-calls variant_target
    fn ctor_of(&mut self, ty: TypeExpr, source: &str, field: &str, arg: &CallArg, x: Expr, span: Span) -> MonoResult<Typed> {
        let target = self.m.variant_target(&ty, source)?;
        Ok((ctor1(&target, field, arg.mode, x, span), ty))
    }

    /// `try e`: `match e  case Ok(v) => v  case Err(e) => return Err(e)  end` (or `Option`).
    // @sace-calls arm
    // @sace-calls ctor1
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls fresh
    // @sace-calls generic
    // @sace-calls match_expr
    // @sace-calls option_payload
    // @sace-calls pat
    // @sace-calls result_payloads
    // @sace-calls value
    // @sace-calls var
    // @sace-calls variant_target
    // @sace-calls unwind_all
pub(crate) fn try_expr(&mut self, inner: &Expr, span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let ret = self.ret.clone();
        let hint = exp.and_then(|e| match (option_payload(Some(&ret)), result_payloads(Some(&ret))) {
            (Some(_), _) => Some(generic("Option", vec![e.clone()])),
            (_, Some((_, err))) => Some(generic("Result", vec![e.clone(), err])),
            _ => None,
        });
        let (x, ty) = self.expr(inner, hint.as_ref())?;
        let v = self.fresh();
        if let Some(payload) = option_payload(Some(&ty)) {
            let some = self.pat(&ty, "Some", &[&v])?;
            let none = self.pat(&ty, "None", &[])?;
            let ret_none = var(&self.m.variant_target(&ret, "None")?);
            let mut none_body = self.unwind_all();
            none_body.push(Stmt::Return { value: Some(ret_none), span });
            let arms = vec![arm(some, vec![value(var(&v))]), arm(none, none_body)];
            return Ok((match_expr(x, arms, span), payload));
        }
        let (payload, _) = result_payloads(Some(&ty)).ok_or_else(|| self.err(format!("`try` on `{ty}`")))?;
        let e = self.fresh();
        let ok = self.pat(&ty, "Ok", &[&v])?;
        let err = self.pat(&ty, "Err", &[&e])?;
        let ret_err = self.m.variant_target(&ret, "Err")?;
        let back = ctor1(&ret_err, "error", ParamMode::Read, var(&e), span);
        let mut err_body = self.unwind_all();
        err_body.push(Stmt::Return { value: Some(back), span });
        let arms = vec![arm(ok, vec![value(var(&v))]), arm(err, err_body)];
        Ok((match_expr(x, arms, span), payload))
    }

        /// Polymorphic helpers; `None` when `callee` is not one.
    // @sace-calls diverges
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls generic
    // @sace-calls hash_call
    // @sace-calls lower_type_args
    // @sace-calls option_helper
    // @sace-calls sub
    // @sace-calls view_call
    // @sace-calls with_expr
    pub(crate) fn poly_call(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        let targ = |cx: &Self, i: usize| type_args.get(i).map(|t| cx.sub(t));
        let out = match (callee, args) {
            ("secret", [a]) => {
                let hint = targ(self, 0).or_else(|| match exp {
                    Some(TypeExpr::Generic { name, args }) if name == "Secret" && args.len() == 1 => Some(args[0].clone()),
                    _ => None,
                });
                let (x, ty) = self.expr(&a.expr, hint.as_ref())?;
                let ty = hint.filter(|_| diverges(&ty)).unwrap_or(ty);
                (x, generic("Secret", vec![ty]))
            }
            ("own", [a]) => {
                let hint = targ(self, 0).or_else(|| match exp {
                    Some(TypeExpr::Generic { name, args }) if name == "Own" && args.len() == 1 => Some(args[0].clone()),
                    _ => None,
                });
                let (x, ty) = self.expr(&a.expr, hint.as_ref())?;
                let ty = hint.filter(|_| diverges(&ty)).unwrap_or(ty);
                let type_args = self.lower_type_args(type_args)?;
                (Expr::Call { callee: callee.into(), args: vec![with_expr(a, x)], span, type_args }, generic("Own", vec![ty]))
            }
            ("unbox", [a]) => {
                let hint = targ(self, 0).or_else(|| exp.cloned()).map(|t| generic("Own", vec![t]));
                let (x, ty) = self.expr(&a.expr, hint.as_ref())?;
                let inner = match ty {
                    TypeExpr::Generic { name, args } if name == "Own" && args.len() == 1 => args[0].clone(),
                    other => return Err(self.err(format!("`unbox` of `{other}`"))),
                };
                let type_args = self.lower_type_args(type_args)?;
                (Expr::Call { callee: callee.into(), args: vec![with_expr(a, x)], span, type_args }, inner)
            }
            ("isSome" | "isNone" | "isOk" | "isErr" | "unwrapOr" | "okOr" | "withContext", _) => {
                return self.option_helper(callee, type_args, args, span, exp).map(Some);
            }
            ("hash", [a]) => self.hash_call(a, targ(self, 0))?,
            _ => return self.view_call(callee, args, span, exp),
        };
        Ok(Some(out))
    }

    /// `isSome` .. `withContext` as one `match` on the first operand (held in a fresh local).
    // @sace-calls arm
    // @sace-calls boolean
    // @sace-calls ctor1
    // @sace-calls diverges
    // @sace-calls err
    // @sace-calls evaluate
    // @sace-calls expr
    // @sace-calls fresh
    // @sace-calls generic
    // @sace-calls let_
    // @sace-calls lower_ty
    // @sace-calls match_expr
    // @sace-calls named
    // @sace-calls new
    // @sace-calls option_payload
    // @sace-calls pat
    // @sace-calls result_payloads
    // @sace-calls sub
    // @sace-calls value
    // @sace-calls var
    // @sace-calls variant_target
    fn option_helper(&mut self, callee: &str, type_args: &[TypeExpr], args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let targs: Vec<TypeExpr> = type_args.iter().map(|t| self.sub(t)).collect();
        let first_hint = match (callee, targs.as_slice()) {
            ("isSome" | "isNone" | "unwrapOr" | "okOr", [a, ..]) => Some(generic("Option", vec![a.clone()])),
            ("isOk" | "isErr" | "withContext", [a, e, ..]) => Some(generic("Result", vec![a.clone(), e.clone()])),
            ("unwrapOr", []) => exp.map(|t| generic("Option", vec![t.clone()])),
            ("okOr", []) => result_payloads(exp).map(|(a, _)| generic("Option", vec![a])),
            _ => None,
        };
        let first = args.first().ok_or_else(|| self.err(format!("`{callee}` needs an argument")))?;
        let (x, ty) = self.expr(&first.expr, first_hint.as_ref())?;
        let is_option = option_payload(Some(&ty)).is_some();
        let (yes, no) = if is_option { ("Some", "None") } else { ("Ok", "Err") };
        let no_binds: &[&str] = if is_option { &[] } else { &["_"] };
        if let Some(want) = callee.strip_prefix("is") {
            let binds: &[&str] = if want == "None" { &[] } else { &["_"] };
            let arms = vec![arm(self.pat(&ty, want, binds)?, vec![value(boolean(true))]), arm(Pattern::Wildcard, vec![value(boolean(false))])];
            return Ok((match_expr(x, arms, span), TypeExpr::named("Bool")));
        }
        let payload = option_payload(Some(&ty))
            .or_else(|| result_payloads(Some(&ty)).map(|(t, _)| t))
            .ok_or_else(|| self.err(format!("`{callee}` on `{ty}`")))?;
        let second = args.get(1).ok_or_else(|| self.err(format!("`{callee}` needs two arguments")))?;
        let second_hint = match callee {
            "unwrapOr" => Some(payload.clone()),
            "okOr" => targs.get(1).cloned().or_else(|| result_payloads(exp).map(|(_, e)| e)),
            _ => targs.get(2).cloned().or_else(|| result_payloads(exp).map(|(_, e)| e)),
        };
        let (d, dt) = self.expr(&second.expr, second_hint.as_ref())?;
        let dt = second_hint.filter(|_| diverges(&dt)).unwrap_or(dt);
        let v = self.fresh();
        let mut yes_body = self.evaluate(&d, &dt)?;
        let yes_pat = self.pat(&ty, yes, &[&v])?;
        let no_pat = self.pat(&ty, no, no_binds)?;
        let mut no_body = Vec::new();
        let (out_ty, yes_value, no_value) = if callee == "unwrapOr" {
            // The default was typed by its context, which the arm tail no longer provides
            // (`unwrapOr(opt_i32, 1 + 2)`), so anything but a plain name is re-bound to it.
            let no_value = if !matches!(&d, Expr::Var(..)) {
                let tmp = self.fresh();
                no_body.push(let_(&tmp, Some(self.m.lower_ty(&payload)?), d));
                var(&tmp)
            } else {
                d
            };
            (payload.clone(), var(&v), no_value)
        } else {
            let out = generic("Result", vec![payload.clone(), dt]);
            let ok = self.m.variant_target(&out, "Ok")?;
            let err = self.m.variant_target(&out, "Err")?;
            (out, ctor1(&ok, "value", ParamMode::Read, var(&v), span), ctor1(&err, "error", second.mode, d, span))
        };
        yes_body.push(value(yes_value));
        no_body.push(value(no_value));
        let arms = vec![arm(yes_pat, yes_body), arm(no_pat, no_body)];
        Ok((match_expr(x, arms, span), out_ty))
    }

    /// `hash(x)` -> `__sal_hash_<T>(sal_rt_hash_init(), x)`.
    // @sace-calls call
    // @sace-calls expr
    // @sace-calls hash_expr
    // @sace-calls named
    // @sace-calls new
    fn hash_call(&mut self, a: &CallArg, hint: Option<TypeExpr>) -> MonoResult<Typed> {
        let (x, ty) = self.expr(&a.expr, hint.as_ref())?;
        let hashed = self.m.hash_expr(&ty, call("sal_rt_hash_init", Vec::new()), x)?;
        Ok((hashed, TypeExpr::named("UInt64")))
    }

        /// `Slice<T>` / `StrSlice` views (unchanged calls with rewritten operands).
    // @sace-calls canon
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls from_builtin
    // @sace-calls generic
    // @sace-calls int
    // @sace-calls with_expr
    fn view_call(&mut self, callee: &str, args: &[CallArg], span: Span, exp: Option<&TypeExpr>) -> MonoResult<Option<Typed>> {
        use crate::mir::ViewOp;
        let Some(op) = ViewOp::from_builtin(callee) else {
            return Ok(None);
        };
        let slice_hint = |t: &TypeExpr| generic("Slice", vec![t.clone()]);
        let (hints, ret): (Vec<Option<TypeExpr>>, Option<TypeExpr>) = match op {
            ViewOp::AsSlice => (vec![None], None),
            ViewOp::SubSlice => (vec![exp.cloned(), Some(int()), Some(int())], None),
            ViewOp::SliceGet => (vec![exp.map(slice_hint), None], None),
            ViewOp::SliceLength | ViewOp::StrLength => (vec![None], Some(int())),
            ViewOp::AsStrSlice => (vec![Some(TypeExpr::named("String"))], Some(TypeExpr::named("StrSlice"))),
            ViewOp::StrSubSlice => (vec![None, Some(int()), Some(int())], Some(TypeExpr::named("StrSlice"))),
            ViewOp::StrByteAt => (vec![None, None], Some(int())),
            ViewOp::StrEquals => (vec![None, None], Some(TypeExpr::named("Bool"))),
        };
        let mut out = Vec::with_capacity(args.len());
        let mut first = None;
        for (i, arg) in args.iter().enumerate() {
            let (x, ty) = self.expr(&arg.expr, hints.get(i).cloned().flatten().as_ref())?;
            first.get_or_insert(ty);
            out.push(with_expr(arg, x));
        }
        let first = first.ok_or_else(|| self.err(format!("`{callee}` needs an argument")))?;
        let elem = match &first {
            TypeExpr::Array { elem, .. } => Some(canon(elem)),
            TypeExpr::Generic { args, .. } if args.len() == 1 => Some(args[0].clone()),
            _ => None,
        };
        let ty = match (op, ret, elem) {
            (_, Some(ty), _) => ty,
            (ViewOp::AsSlice, None, Some(elem)) => generic("Slice", vec![elem]),
            (ViewOp::SubSlice, None, _) => first,
            (ViewOp::SliceGet, None, Some(elem)) => elem,
            _ => return Err(self.err(format!("`{callee}` on `{first}`"))),
        };
        Ok(Some((Expr::Call { callee: callee.to_string(), args: out, span, type_args: Vec::new() }, ty)))
    }
    /// Wraps `expr` in `Expr::Cast { ty: target, .. }` when `target` is a refined alias with
    /// predicates and `actual` is not already that exact alias, so `SAL-MIR` lowering emits
    /// the `TRAP_CONTRACT` refinement guard.
    pub(crate) fn guard_refined_arg(&self, expr: Expr, actual: &TypeExpr, target: &TypeExpr, span: Span) -> Expr {
        if !self.m.table.alias_predicates(target).is_empty() && !self.m.table.types_alias_equal(actual, target) {
            Expr::Cast { expr: Box::new(expr), ty: target.clone(), span }
        } else {
            expr
        }
    }
}

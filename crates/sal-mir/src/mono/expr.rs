//! Expression rewriting with bidirectional typing (the checker's contextual-type rules).
//!
//! Every rewrite returns the rewritten expression with its concrete *source* type
//! (`Option<Int>`, `Box<Int32>`); target spellings are produced by `Mono::lower_ty`.

use super::Mono;
use super::build::named;
use super::infer::{
    float_literal_type, operand_priority, int_literal_type, is_integer, diverges, never_ty, option_payload,
};
use super::mangle::canon;
use super::scope::Slot;
use super::{MonoError, MonoResult};
use sal_core::ast::{BinOp, CallArg, ContractClause, Expr, MatchArm, Span, Stmt, TypeExpr, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// A rewritten expression and its concrete source type.
pub(crate) type Typed = (Expr, TypeExpr);

/// Rewriting state of one concrete function body.
pub(crate) struct FnCx<'m> {
    pub(crate) m: &'m mut Mono,
    pub(crate) symbol: String,
    pub(crate) namespace: Vec<String>,
    pub(crate) ret: TypeExpr,
    pub(super) scopes: Vec<BTreeMap<String, Slot>>,
    pub(crate) subst: BTreeMap<String, TypeExpr>,
    pub(super) fresh: u32,
    /// `__sal_` identifiers the user wrote in this function (never reused by `fresh`).
    pub(super) taken: BTreeSet<String>,
    pub(super) depth: usize,
    pub(super) defers: Vec<Vec<Vec<Stmt>>>,
    pub(super) loop_defer_depths: Vec<usize>,
}

impl<'m> FnCx<'m> {
    pub(crate) fn new(m: &'m mut Mono, symbol: &str, namespace: Vec<String>, ret: TypeExpr, subst: BTreeMap<String, TypeExpr>) -> Self {
        Self { m, symbol: symbol.to_string(), namespace, ret, scopes: vec![BTreeMap::new()], subst, fresh: 0, taken: BTreeSet::new(), depth: 0, defers: vec![Vec::new()], loop_defer_depths: Vec::new() }
    }

    // @sace-calls ty
    pub(crate) fn err(&self, message: impl Into<String>) -> MonoError {
        MonoError::ty(&self.symbol, message)
    }

    /// `ty` with the function's type parameters substituted (canonical).
    // @sace-calls canon
    pub(crate) fn sub(&self, ty: &TypeExpr) -> TypeExpr {
        canon(&ty.substitute(&self.subst))
    }

    // @sace-calls bind
    // @sace-calls expr
    // @sace-calls pop_scope
    // @sace-calls push_scope
    pub(crate) fn contract(&mut self, clause: &ContractClause) -> MonoResult<ContractClause> {
        Ok(match clause {
            ContractClause::Requires(e, span) => ContractClause::Requires(self.expr(e, None)?.0, *span),
            ContractClause::Decreases(e, span) => ContractClause::Decreases(self.expr(e, None)?.0, *span),
            ContractClause::Ensures(e, span) => {
                self.push_scope();
                let ret = self.ret.clone();
                self.bind("result", ret);
                let out = self.expr(e, None);
                self.pop_scope();
                ContractClause::Ensures(out?.0, *span)
            }
        })
    }

    /// Rewrites `e` under the contextual type `exp`, one nesting level deeper.
    // @sace-calls enter
    // @sace-calls expr_inner
    // @sace-calls leave
    pub(crate) fn expr(&mut self, e: &Expr, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        self.enter()?;
        let out = self.expr_inner(e, exp);
        self.leave();
        out
    }

    // @sace-calls array_lit
    // @sace-calls binary
    // @sace-calls branch_expr
    // @sace-calls call
    // @sace-calls canon
    // @sace-calls cast
    // @sace-calls expr
    // @sace-calls field_access
    // @sace-calls float_literal_type
    // @sace-calls int_literal_type
    // @sace-calls method_call
    // @sace-calls named
    // @sace-calls new
    // @sace-calls try_expr
    // @sace-calls unary
    // @sace-calls var
    // @sace-calls closure_expr
    // @sace-calls member_call
    fn expr_inner(&mut self, e: &Expr, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        match e {
            Expr::IntLit(..) => Ok((e.clone(), int_literal_type(exp.map(|t| self.m.table.peel_type_aliases(t))))),
            Expr::FloatLit(..) => Ok((e.clone(), float_literal_type(exp))),
            Expr::BoolLit(..) => Ok((e.clone(), named("Bool"))),
            Expr::StrLit(..) => Ok((e.clone(), TypeExpr::named("String"))),
            Expr::Var(name, span) => self.var(name, *span, exp),
            Expr::UnitWrap { expr, unit, span } => {
                let base = self.m.table.units.get(unit).map(|u| canon(&u.base));
                let (inner, _) = self.expr(expr, base.as_ref())?;
                Ok((Expr::UnitWrap { expr: Box::new(inner), unit: unit.clone(), span: *span }, TypeExpr::named(unit)))
            }
            Expr::Cast { expr, ty, span } => self.cast(expr, ty, *span),
            Expr::Unary { op, expr, span } => self.unary(*op, expr, *span, exp),
            Expr::Binary { op, lhs, rhs, span } => self.binary(*op, lhs, rhs, *span, exp),
            Expr::FieldAccess { base, field, span } => self.field_access(base, field, *span),
            Expr::Call { callee, args, span, .. } if callee.starts_with("$spec.") => {
                let mut args = args.clone();
                let ty = match args.as_mut_slice() {
                    [lo, hi, predicate] => {
                        let ((l, ty), (h, _)) = self.operands(&lo.expr, &hi.expr, None)?;
                        lo.expr = l;
                        hi.expr = h;
                        let var = predicate.name.as_deref().ok_or_else(|| self.err("missing binder"))?;
                        self.push_scope();
                        self.bind(var, ty);
                        let body = self.expr(&predicate.expr, Some(&named("Bool")));
                        self.pop_scope();
                        predicate.expr = body?.0;
                        named("Bool")
                    }
                    [value] => {
                        value.expr = self.expr(&value.expr, None)?.0;
                        TypeExpr::unit()
                    }
                    _ => return Err(self.err("invalid spec operands")),
                };
                Ok((Expr::Call { callee: callee.clone(), args, span: *span, type_args: vec![] }, ty))
            }
            Expr::Call { callee, args, span, type_args } => self.call(callee, type_args, args, *span, exp),
            Expr::MethodCall { receiver, method, args, span } => self.member_call(receiver, method, args, *span, exp),
            Expr::Old { expr, span } => {
                let (inner, ty) = self.expr(expr, exp)?;
                Ok((Expr::Old { expr: Box::new(inner), span: *span }, ty))
            }
            Expr::Try { expr, span } => self.try_expr(expr, *span, exp),
            Expr::If { .. } | Expr::Match { .. } => self.branch_expr(e, exp),
            Expr::ArrayLit { elements, span, repeat } => self.array_lit(elements, *span, *repeat, exp),
            Expr::Closure { .. } | Expr::CallExpr { .. } => self.closure_expr(e, exp),
            Expr::Unsafe { .. } => Err(self.err("`unsafe do` expression is not lowered in monomorphization")),
        }
    }

    /// Locals, variants (bare `None` and payload-free generic variants need `exp`) and `Unit`.
    // @sace-calls canon
    // @sace-calls err
    // @sace-calls is_generic_decl
    // @sace-calls local
    // @sace-calls named
    // @sace-calls option_payload
    // @sace-calls variant_target
    // @sace-calls closure_var
    // @sace-calls known_bound
    fn var(&mut self, name: &str, span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        // @sace-calls local_binding
        if let Some((emitted, ty)) = self.local_binding(name) {
            return Ok((Expr::Var(emitted, span), ty));
        }
        if self.known_bound(name).is_some() {
            return self.closure_var(name, span, exp);
        }
        if name == "None" {
            let payload = option_payload(exp).ok_or_else(|| self.err("`None` needs an expected `Option<T>` type"))?;
            let ty = canon(&TypeExpr::Generic { name: "Option".into(), args: vec![payload] });
            return Ok((Expr::Var(self.m.variant_target(&ty, "None")?, span), ty));
        }
        if let Some(choice) = self.m.table.variants_to_choice.get(name).cloned() {
            if !self.m.is_generic_decl(&choice) {
                return Ok((Expr::Var(name.to_string(), span), TypeExpr::named(&choice)));
            }
            let ty = match exp {
                Some(ty @ TypeExpr::Generic { name: n, .. }) if *n == choice => canon(ty),
                _ => return Err(self.err(format!("cannot infer the type arguments of variant `{name}`"))),
            };
            return Ok((Expr::Var(self.m.variant_target(&ty, name)?, span), ty));
        }
        if matches!(name, "Unit" | "$unit") {
            return Ok((Expr::Var(name.to_string(), span), TypeExpr::unit()));
        }
        self.closure_var(name, span, exp)
    }

    // @sace-calls expr
    // @sace-calls lower_ty
    // @sace-calls new
    // @sace-calls sub
    fn cast(&mut self, inner: &Expr, ty: &TypeExpr, span: Span) -> MonoResult<Typed> {
        let target = self.sub(ty);
        let is_float_lit = |e: &Expr| match e {
            Expr::FloatLit(..) => true,
            Expr::Unary { op: UnaryOp::Neg, expr, .. } => matches!(expr.as_ref(), Expr::FloatLit(..)),
            _ => false,
        };
        let literal_exp = match &target {
            TypeExpr::Named(n) if IntWidth::from_type_name(n).is_some() && inner.integer_literal().is_some() => true,
            TypeExpr::Named(n) => n == "Decimal" && is_float_lit(inner),
            _ => false,
        };
        let (x, _) = self.expr(inner, literal_exp.then_some(&target))?;
        let lowered = self.m.lower_ty(&target)?;
        Ok((Expr::Cast { expr: Box::new(x), ty: lowered, span }, target))
    }

    // @sace-calls expr
    // @sace-calls is_integer
    // @sace-calls named
    // @sace-calls new
    fn unary(&mut self, op: UnaryOp, inner: &Expr, span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let (x, ty) = match op {
            UnaryOp::Neg => self.expr(inner, exp)?,
            UnaryOp::Not => (self.expr(inner, None)?.0, named("Bool")),
            UnaryOp::BitNot => self.expr(inner, exp.filter(|t| is_integer(t)))?,
        };
        Ok((Expr::Unary { op, expr: Box::new(x), span }, ty))
    }

    /// Both operands of a binary operator, typed like the checker's `check_binary_operands`.
    // @sace-calls expr
    // @sace-calls operand_priority
    pub(crate) fn operands(&mut self, lhs: &Expr, rhs: &Expr, hint: Option<&TypeExpr>) -> MonoResult<(Typed, Typed)> {
        if hint.is_none() && operand_priority(lhs) > operand_priority(rhs) {
            let r = self.expr(rhs, None)?;
            let l = self.expr(lhs, Some(&r.1))?;
            return Ok((l, r));
        }
        let l = self.expr(lhs, hint)?;
        // Arrays and every generic type (`Option`, `Result`, user `Maybe<T>`) type a payload-free
        // right operand (`c == Empty`, `o == None`) from the left one.
        let sibling = self.m.table.is_numeric_type(&l.1) || matches!(&l.1, TypeExpr::Array { .. } | TypeExpr::Generic { .. });
        let r_hint = if sibling { Some(l.1.clone()) } else { hint.cloned() };
        let r = self.expr(rhs, r_hint.as_ref())?;
        Ok((l, r))
    }

    // @sace-calls compare
    // @sace-calls diverges
    // @sace-calls expr
    // @sace-calls is_integer
    // @sace-calls named
    // @sace-calls new
    // @sace-calls operands
    fn binary(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr, span: Span, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let rebuild = |l: Expr, r: Expr| Expr::Binary { op, lhs: Box::new(l), rhs: Box::new(r), span };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                let hint = exp.filter(|t| self.m.table.is_numeric_type(t)).cloned();
                let ((l, lt), (r, _)) = self.operands(lhs, rhs, hint.as_ref())?;
                if op == BinOp::Add && lt == named("String") {
                    let args = vec![
                        CallArg { mode: sal_core::ast::ParamMode::Read, name: None, expr: l, span: lhs.span() },
                        CallArg { mode: sal_core::ast::ParamMode::Read, name: None, expr: r, span: rhs.span() },
                    ];
                    return Ok((
                        Expr::Call { callee: "stringConcat".to_string(), args, span, type_args: Vec::new() },
                        named("String"),
                    ));
                }
                Ok((rebuild(l, r), lt))
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let (l, r) = self.operands(lhs, rhs, None)?;
                let ty = if diverges(&l.1) { r.1.clone() } else { l.1.clone() };
                Ok((self.compare(op, l.0, r.0, &ty, span)?, named("Bool")))
            }
            BinOp::And | BinOp::Or => {
                let (l, _) = self.expr(lhs, None)?;
                let (r, _) = self.expr(rhs, None)?;
                Ok((rebuild(l, r), named("Bool")))
            }
            // `a implies b` is `not a or b`: later passes and backends never see `Implies`.
            BinOp::Implies => {
                let (l, _) = self.expr(lhs, None)?;
                let (r, _) = self.expr(rhs, None)?;
                let not_l = Expr::Unary { op: UnaryOp::Not, expr: Box::new(l), span };
                Ok((Expr::Binary { op: BinOp::Or, lhs: Box::new(not_l), rhs: Box::new(r), span }, named("Bool")))
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor | BinOp::Shl | BinOp::Shr => {
                let hint = exp.filter(|t| is_integer(t)).cloned();
                let ((l, lt), (r, _)) = self.operands(lhs, rhs, hint.as_ref())?;
                Ok((rebuild(l, r), lt))
            }
        }
    }

    // @sace-calls canon
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls new
    fn field_access(&mut self, base: &Expr, field: &str, span: Span) -> MonoResult<Typed> {
        let (b, bt) = self.expr(base, None)?;
        let ty = self
            .m
            .table
            .record_instance(&bt)
            .and_then(|(_, fields)| fields.into_iter().find(|f| f.name == field))
            .map(|f| canon(&f.ty))
            .ok_or_else(|| self.err(format!("no field `{field}` on `{bt}`")))?;
        Ok((Expr::FieldAccess { base: Box::new(b), field: field.to_string(), span }, ty))
    }

    // @sace-calls canon
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls new
    // @sace-calls sig_args
    pub(crate) fn method_call(&mut self, r: Expr, rt: &TypeExpr, method: &str, args: &[CallArg], span: Span) -> MonoResult<Typed> {
        let sig = match &rt {
            TypeExpr::Named(n) => self.m.table.interfaces.get(n).and_then(|i| i.methods.iter().find(|m| m.name == method)).cloned(),
            _ => None,
        }
        .ok_or_else(|| self.err(format!("no method `{method}` on `{rt}`")))?;
        let params: Vec<TypeExpr> = sig.params.iter().map(|p| canon(&p.ty)).collect();
        let args = self.sig_args(args, &params)?;
        Ok((Expr::MethodCall { receiver: Box::new(r), method: method.to_string(), args, span }, canon(&sig.ret)))
    }

    /// A block (its own scope) whose tail statement yields the value of an `if` / `match`
    /// expression branch; the type is `None` when the branch diverges.
    // @sace-calls pop_scope
    // @sace-calls push_scope
    // @sace-calls value_tail
    pub(crate) fn value_block(&mut self, body: &[Stmt], exp: Option<&TypeExpr>) -> MonoResult<(Vec<Stmt>, Option<TypeExpr>)> {
        self.push_scope();
        let out = self.value_tail(body, exp);
        self.pop_scope();
        out
    }

    // @sace-calls diverges
    // @sace-calls expr
    // @sace-calls new
    // @sace-calls stmt
    // @sace-calls stmts_then
    // @sace-calls finish_value_tail
// @sace-calls stmts_then
fn value_tail(&mut self, body: &[Stmt], exp: Option<&TypeExpr>) -> MonoResult<(Vec<Stmt>, Option<TypeExpr>)> {
        let Some((tail, init)) = body.split_last() else {
            return Ok((Vec::new(), None));
        };
        let mut stmts = self.stmts_then(init, std::slice::from_ref(tail))?;
        let ty = self.finish_value_tail(&mut stmts, tail, exp)?;
        Ok((stmts, ty))
    }

    // @sace-calls arm
    // @sace-calls expr
    // @sace-calls named
    // @sace-calls never_ty
    // @sace-calls new
    // @sace-calls value_block
    /// An expression-valued `if` / `match`: without a contextual type, the first non-diverging
    /// branch types the rest (`if c { Some(1) } else { None }`).
    fn branch_expr(&mut self, e: &Expr, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let mut inferred = exp.cloned();
        let mut first = None;
        let mut literal = None;
        let mut note = |body: &[Stmt], ty: Option<TypeExpr>, inferred: &mut Option<TypeExpr>| {
            if let Some(ty) = ty {
                if matches!(body.last(), Some(Stmt::Expr { expr, .. }) if expr.is_untyped_numeric()) {
                    literal.get_or_insert(ty);
                    return;
                }
                inferred.get_or_insert_with(|| ty.clone());
                first.get_or_insert(ty);
            }
        };
        let out = match e {
            Expr::If { cond, then_body, else_body, span } => {
                let (c, _) = self.expr(cond, Some(&named("Bool")))?;
                let (then_body, t1) = self.value_block(then_body, inferred.as_ref())?;
                note(&then_body, t1, &mut inferred);
                let (else_body, t2) = self.value_block(else_body, inferred.as_ref())?;
                note(&else_body, t2, &mut inferred);
                Expr::If { cond: Box::new(c), then_body, else_body, span: *span }
            }
            Expr::Match { scrutinee, arms, span } => {
                let (s, st) = self.expr(scrutinee, None)?;
                let mut out = Vec::with_capacity(arms.len());
                for arm in arms {
                    let (arm, ty) = self.arm(arm, &st, Some(inferred.as_ref()))?;
                    note(&arm.body, ty, &mut inferred);
                    out.push(arm);
                }
                Expr::Match { scrutinee: Box::new(s), arms: out, span: *span }
            }
            _ => return self.expr(e, exp),
        };
        Ok((out, first.or(literal).unwrap_or_else(never_ty)))
    }

    /// One `match` arm: the rewritten pattern binds payload locals for its body (shadowing any
    /// known closure of the same name). With `value = Some(exp)` the body is a value branch.
    // @sace-calls bind
    // @sace-calls block
    // @sace-calls pattern
    // @sace-calls pop_scope
    // @sace-calls push_scope
    // @sace-calls value_block
    pub(crate) fn arm(&mut self, arm: &MatchArm, scr: &TypeExpr, value: Option<Option<&TypeExpr>>) -> MonoResult<(MatchArm, Option<TypeExpr>)> {
        let (mut pattern, binds) = self.pattern(&arm.pattern, scr)?;
        self.push_scope();
        let mut renamed = std::collections::BTreeMap::new();
        for (name, ty) in binds {
            // @sace-calls bind_local
            let emitted = self.bind_local(&name, ty);
            renamed.insert(name, emitted);
        }
        if let sal_core::ast::Pattern::Variant { bindings, .. } = &mut pattern {
            for b in bindings { if let Some(emitted) = renamed.get(b.as_str()) { *b = emitted.clone(); } }
        }
        let out = match value {
            Some(exp) => self.value_block(&arm.body, exp),
            None => self.block(&arm.body).map(|b| (b, None)),
        };
        self.pop_scope();
        let (body, ty) = out?;
        Ok((MatchArm { pattern, body, span: arm.span }, ty))
    }

    // @sace-calls canon
    // @sace-calls diverges
    // @sace-calls err
    // @sace-calls expr
    // @sace-calls new
        fn array_lit(&mut self, elements: &[Expr], span: Span, repeat: Option<usize>, exp: Option<&TypeExpr>) -> MonoResult<Typed> {
        let mut elem = match exp { Some(TypeExpr::Array { elem, .. }) => Some(elem.as_ref().clone()), _ => None };
        let mut out = Vec::with_capacity(elements.len());
        for element in elements {
            let (x, ty) = self.expr(element, elem.as_ref())?;
            if elem.is_none() && !diverges(&ty) { elem = Some(ty.clone()); }
            // @sace-calls guard_refined_arg
            let x = match &elem { Some(t) => self.guard_refined_arg(x, &ty, t, element.span()), None => x };
            out.push(x);
        }
        let elem = elem.ok_or_else(|| self.err("cannot type an empty array literal"))?;
        let size = repeat.unwrap_or(elements.len());
        Ok((Expr::ArrayLit { elements: out, span, repeat }, TypeExpr::Array { elem: Box::new(canon(&elem)), size }))
    }
}

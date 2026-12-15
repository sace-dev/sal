use super::arrays::check_array_lit;
use super::binary::check_binary_expr;
use super::bitwise::check_bit_not;
use super::branch_expr::{branch_expr_may_exit, check_branch_expr, collect_branch_root_vars};
use super::builtins::check_builtin_variant_var;
use super::closures::syntactic_captures;
use super::const_eval::{
    check_const_int_for_type, check_float_literal, check_int_literal, check_old_expr, check_try_expr,
};
use super::{FnChecker, MAX_CHECK_DEPTH};
use crate::ast::{Expr, Span, TypeExpr, UnaryOp};
use crate::numeric::IntWidth;
use std::collections::BTreeSet;

/// Controls whether a fresh linear `must` rvalue is permitted at an expression position.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LinearSink {
    Deny,
    Allow,
}

pub(super) fn expr_contains_try(expr: &Expr) -> bool {
    match expr {
        Expr::Try { .. } => true,
        Expr::IntLit(_, _)
        | Expr::FloatLit(_, _, _)
        | Expr::BoolLit(_, _)
        | Expr::StrLit(_, _)
        | Expr::Var(_, _)
        | Expr::Closure { .. } => false,
        Expr::UnitWrap { expr, .. }
        | Expr::Cast { expr, .. }
        | Expr::Unary { expr, .. }
        | Expr::FieldAccess { base: expr, .. }
        | Expr::Old { expr, .. } => expr_contains_try(expr),
        Expr::Binary { lhs, rhs, .. } => expr_contains_try(lhs) || expr_contains_try(rhs),
        Expr::Call { args, .. } => args.iter().any(|a| expr_contains_try(&a.expr)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            expr_contains_try(receiver) || args.iter().any(|a| expr_contains_try(&a.expr))
        }
        // @sace-calls branch_expr_may_exit
        Expr::If { .. } | Expr::Match { .. } | Expr::ArrayLit { .. } => branch_expr_may_exit(expr),
    }
}

pub(super) fn collect_expr_root_vars(expr: &Expr, out: &mut BTreeSet<String>) {
    match expr {
        Expr::Var(name, _) => {
            out.insert(name.clone());
        }
        Expr::FieldAccess { base, .. }
        | Expr::UnitWrap { expr: base, .. }
        | Expr::Cast { expr: base, .. }
        | Expr::Unary { expr: base, .. }
        | Expr::Old { expr: base, .. }
        | Expr::Try { expr: base, .. } => collect_expr_root_vars(base, out),
        Expr::Binary { lhs, rhs, .. } => {
            collect_expr_root_vars(lhs, out);
            collect_expr_root_vars(rhs, out);
        }
        Expr::Call { args, .. } => args.iter().for_each(|a| collect_expr_root_vars(&a.expr, out)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            collect_expr_root_vars(receiver, out);
            args.iter().for_each(|a| collect_expr_root_vars(&a.expr, out));
        }
        // @sace-calls collect_branch_root_vars
        Expr::If { .. } | Expr::Match { .. } | Expr::ArrayLit { .. } => collect_branch_root_vars(expr, out),
        // A closure mentions every outer place it captures.
        // @sace-calls syntactic_captures
        Expr::Closure { params, body, .. } => out.extend(syntactic_captures(params, body).into_keys()),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => {}
    }
}

impl<'a> FnChecker<'a> {
    pub(super) fn check_var(
        &mut self,
        name: &str,
        span: Span,
        allow_move_must: bool,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        if let Some(b) = self.locals.get(name).cloned() {
            if self.moved_ids.contains(&b.id) {
                self.push(
                    span,
                    format!("use of moved value `{name}` (previously consumed via `take`)"),
                    None,
                );
            } else if self.table.is_must_type(&b.ty) && !(allow_move_must && b.is_must) {
                self.push(
                    span,
                    format!(
                        "cannot copy or read linear `must` value `{name}: {}` without `take` or `return`",
                        b.ty
                    ),
                    Some(format!("transfer `{name}` with `take {name}` or `return {name}`")),
                );
            }
            return Some(b.ty);
        }
        if let Some(choice_name) = self.table.variants_to_choice.get(name).cloned() {
            // @sace-calls variant_value_type
            return self.variant_value_type(name, &choice_name, expected, span);
        }
        if name == "Unit" {
            return Some(TypeExpr::unit());
        }
        // @sace-calls check_builtin_variant_var
        if let Some(res) = check_builtin_variant_var(self, name, span, expected) {
            return res;
        }
        // A private desugaring name (`$take0`) is only unbound after an already-reported error.
        if !name.starts_with('$') {
            self.push(span, format!("unknown identifier `{name}`"), None);
        }
        None
    }

    fn check_unit_wrap(&mut self, expr: &Expr, unit: &str, span: Span) -> Option<TypeExpr> {
        let Some(base_ty) = self.table.units.get(unit).map(|u| u.base.clone()) else {
            let _ = self.check_expr(expr);
            self.push(span, format!("unknown unit `{unit}`"), None);
            return None;
        };
        let inner_ty = self.check_expr_expected(expr, Some(&base_ty))?;
        if !self.table.types_equal(&inner_ty, &base_ty) {
            self.push(span, format!("unit `{unit}` requires base type `{base_ty}`, got `{inner_ty}`"), None);
            return None;
        }
        Some(TypeExpr::named(unit))
    }

    fn check_cast(&mut self, expr: &Expr, ty: &TypeExpr, span: Span) -> Option<TypeExpr> {
        if !self.table.is_valid_type(ty) {
            let _ = self.check_expr(expr);
            self.diags.push(super::table::unknown_type_diag(
                self.symbol,
                span,
                format!("unknown target cast type `{ty}`"),
                ty,
            ));
            return None;
        }
        if let TypeExpr::Named(target_name) = ty {
            // The cast gives a literal its type. An arithmetic operand has its
            // own type and must complete successfully before conversion.
            if IntWidth::from_type_name(target_name).is_some()
                && let Some(value) = expr.integer_literal()
            {
                return check_int_literal(self, value, span, Some(ty));
            }
            if target_name == "Decimal" {
                let float_lit = match expr {
                    Expr::FloatLit(_, raw, _) => Some((raw.as_str(), false)),
                    Expr::Unary { op: UnaryOp::Neg, expr: inner, .. } => match inner.as_ref() {
                        Expr::FloatLit(_, raw, _) => Some((raw.as_str(), true)),
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((raw, neg)) = float_lit {
                    return check_float_literal(self, raw, neg, span, Some(ty));
                }
            }
        }
        let inner_ty = self.check_expr(expr)?;
        let wide = |t: &TypeExpr| matches!(t, TypeExpr::Named(n) if matches!(n.as_str(), "Int128" | "UInt128"));
        let real = |t: &TypeExpr| matches!(t, TypeExpr::Named(n) if matches!(n.as_str(), "Decimal" | "Float" | "Float32" | "Float64"));
        if (wide(ty) && real(&inner_ty)) || (wide(&inner_ty) && real(ty)) {
            self.push(span, "128-bit integer casts require integer operands", None);
            return None;
        }
        let is_unit = |t: &TypeExpr| matches!(t, TypeExpr::Named(u) if self.table.units.contains_key(u));
        if is_unit(&inner_ty) && is_unit(ty) && !self.table.types_equal(&inner_ty, ty) {
            self.push(
                span,
                format!("cannot cast unit `{inner_ty}` as a different unit `{ty}`: distinct units never mix"),
                Some(format!("convert to the base type first if the relabeling is intended, e.g. `(x as <base>) as {ty}`")),
            );
            return None;
        }
        let allowed = self.table.types_equal(&inner_ty, ty)
            || matches!(&inner_ty, TypeExpr::Named(u) if self.table.units.get(u).is_some_and(|ud| self.table.types_equal(&ud.base, ty)))
            || matches!(ty, TypeExpr::Named(u) if self.table.units.get(u).is_some_and(|ud| self.table.types_equal(&ud.base, &inner_ty)))
            || (self.table.is_numeric_type(&inner_ty) && self.table.is_numeric_type(ty));
        if !allowed {
            self.push(span, format!("cannot cast `{inner_ty}` as `{ty}`"), None);
            return None;
        }
        Some(ty.clone())
    }

    fn check_unary(
        &mut self,
        full_expr: &Expr,
        op: UnaryOp,
        expr: &Expr,
        span: Span,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        match op {
            UnaryOp::Neg => {
                if let Expr::IntLit(n, _) = expr {
                    let Some(neg) = n.checked_neg() else {
                        self.push(span, format!("negating integer literal `{n}` overflows"), None);
                        return None;
                    };
                    return check_int_literal(self, neg, span, expected);
                }
                if let Expr::FloatLit(_, raw, _) = expr {
                    return check_float_literal(self, raw, true, span, expected);
                }
                let ty = self.check_expr_expected(expr, expected)?;
                if !self.table.is_numeric_type(&ty) {
                    self.push(span, format!("cannot negate non-numeric type `{ty}`"), None);
                    return None;
                }
                if let TypeExpr::Named(name) = &ty
                    && IntWidth::from_type_name(name).is_some_and(|w| !w.is_signed())
                {
                    self.push(span, format!("cannot negate unsigned integer type `{ty}`"), None);
                    return None;
                }
                if !check_const_int_for_type(self, full_expr, &ty, span) {
                    return None;
                }
                Some(ty)
            }
            UnaryOp::Not => {
                let ty = self.check_expr(expr)?;
                if ty != TypeExpr::named("Bool") {
                    self.push(span, format!("`not` requires `Bool`, got `{ty}`"), None);
                    return None;
                }
                Some(TypeExpr::named("Bool"))
            }
            // @sace-calls check_bit_not
            UnaryOp::BitNot => check_bit_not(self, expr, span, expected),
        }
    }

    pub(super) fn borrow_local(&mut self, name: &str, at: Span) -> Option<TypeExpr> {
        let local = self.locals.get(name)?;
        let ty = local.ty.clone();
        if self.moved_ids.contains(&local.id) {
            self.push(at, format!("use of moved value `{name}` (previously consumed via `take`)"), None);
        }
        Some(ty)
    }

    // @sace-calls borrow_local
    fn check_field_access(&mut self, base: &Expr, field: &str, span: Span) -> Option<TypeExpr> {
        // A projection borrows its local base. Only a destructuring move may
        // extract a field that carries a linear obligation of its own.
        let base_ty = if let Expr::Var(name, at) = base && self.locals.contains_key(name) {
            self.borrow_local(name, *at)?
        } else {
            self.check_expr(base)?
        };
        // @sace-calls record_instance
        if let Some((rec_name, fields)) = self.table.record_instance(&base_ty) {
            if let Some(f) = fields.iter().find(|f| f.name == field) {
                if self.table.is_must_type(&f.ty)
                    && !matches!(base, Expr::Var(name, _) if name.starts_with("$take"))
                {
                    if let Expr::Var(name, at) = base {
                        self.check_var(name, *at, false, None);
                    } else {
                        self.push(span, format!("cannot copy linear field `{field}`; destructure with `take`"), None);
                    }
                }
                return Some(f.ty.clone());
            }
            self.push(span, format!("record `{rec_name}` has no field `{field}`"), None);
            return None;
        }
        self.push(span, format!("cannot access field `{field}` on non-record type `{base_ty}`"), None);
        None
    }

    pub fn check_expr(&mut self, expr: &Expr) -> Option<TypeExpr> {
        // @sace-calls check_expr_with_sink
        self.check_expr_with_sink(expr, None, LinearSink::Deny)
    }

    pub fn check_expr_expected(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        self.check_expr_with_sink(expr, expected, LinearSink::Deny)
    }

    pub(super) fn check_expr_for_sink(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
    ) -> Option<TypeExpr> {
        self.check_expr_with_sink(expr, expected, LinearSink::Allow)
    }

    // @sace-calls check_spec_expr_node
    fn check_expr_with_sink(
        &mut self,
        expr: &Expr,
        expected: Option<&TypeExpr>,
        sink: LinearSink,
    ) -> Option<TypeExpr> {
        if self.depth >= MAX_CHECK_DEPTH {
            self.push(
                expr.span(),
                format!("maximum expression nesting depth ({MAX_CHECK_DEPTH}) exceeded"),
                None,
            );
            return None;
        }
        self.depth += 1;
        self.check_spec_expr_node(expr);
        let res = match expr {
            // @sace-calls check_spec_form
            Expr::Call { callee, args, span, .. } if callee.starts_with("$spec.") => {
                super::loops::check_spec_form(self, callee, args, *span)
            }
            Expr::IntLit(n, span) => check_int_literal(self, *n, *span, expected),
            Expr::FloatLit(_, raw, span) => check_float_literal(self, raw, false, *span, expected),
            Expr::BoolLit(_, _) => Some(TypeExpr::named("Bool")),
            Expr::StrLit(_, _) => Some(TypeExpr::named("String")),
            Expr::Var(name, span) => self.check_var(name, *span, false, expected),
            Expr::UnitWrap { expr, unit, span } => self.check_unit_wrap(expr, unit, *span),
            Expr::Cast { expr, ty, span } => self.check_cast(expr, ty, *span),
            Expr::Unary { op, expr: inner, span } => {
                self.check_unary(expr, *op, inner, *span, expected)
            }
            // @sace-calls check_binary_expr
            Expr::Binary { op, lhs, rhs, span } => {
                check_binary_expr(self, expr, *op, lhs, rhs, *span, expected)
            }
            Expr::FieldAccess { base, field, span } => self.check_field_access(base, field, *span),
            Expr::Call { callee, args, span, type_args } => {
                self.check_call(callee, type_args, args, *span, expected)
            }
            Expr::MethodCall { receiver, method, args, span } => {
                self.check_method_call(receiver, method, args, *span)
            }
            // @sace-calls check_old_expr
            Expr::Old { expr, span } => check_old_expr(self, expr, *span, expected),
            Expr::Try { expr, span } => {
                let ty = check_try_expr(self, expr, *span, expected);
                self.check_no_unconsumed_must(*span);
                ty
            }
            // @sace-calls check_branch_expr
            Expr::If { .. } | Expr::Match { .. } => check_branch_expr(self, expr, expected),
            // @sace-calls check_array_lit
            Expr::ArrayLit { elements, span, repeat } => check_array_lit(self, elements, *span, *repeat, expected),
            // @sace-calls check_closure
            Expr::Closure { params, ret_type, effects, body, span } => {
                self.check_closure(params, ret_type, effects, body, *span)
            }
            // @sace-calls check_call_expr
            Expr::CallExpr { callee, args, span } => self.check_call_expr(callee, args, *span),
        };
        self.depth = self.depth.saturating_sub(1);
        let is_local_place = expr.root_var().is_some_and(|root| self.locals.contains_key(root));
        if sink == LinearSink::Deny
            && let Some(ty) = &res
            && self.table.is_must_type(ty)
            && !is_local_place
        {
            self.push(
                expr.span(),
                format!("linear `must` value of type `{ty}` cannot be discarded outside a consuming sink"),
                Some("bind it with `let`, pass it with `take`, return it, or match on it".to_string()),
            );
            return None;
        }
        res
    }
}

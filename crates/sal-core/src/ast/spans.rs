//! Span erasure and line-offset rewriting. Two parses of one program differ only in their source
//! [`Span`]s when its text moves (`sal fmt` re-indents, joins and splits lines), so
//! [`Module::eq_ignoring_spans`] is the structural "same program" test. Every match and
//! destructuring below names every variant and every field (no `..`, no `_` arm), so a new AST
//! node or `Span` field fails to compile until it is visited here too.

use super::{
    CallArg, ChoiceDecl, ChoiceVariant, ConstDecl, ContractClause, Expr, FiberArm, FiberStmt, Field,
    FlagMember, FlagsDecl, FnDecl, FnSig, GlobalDecl, GuaranteeClause, GuaranteeItem, Item,
    LawClause, LawDecl, MatchArm, Module, Param, RecordDecl, Span, Stmt, TestDecl, TypeExpr,
    UnitDecl, UseDecl,
};

const ZERO: Span = Span::new(0, 0);

impl Module {
    /// Sets every source [`Span`] in the module to `0:0`.
    // @sace-calls map_item_spans
    pub fn strip_spans(&mut self) {
        for item in &mut self.items {
            map_item_spans(item, &mut |span| *span = ZERO);
        }
    }

    /// Shifts every non-zero source line in `self` forward by `delta` (for multi-file merging).
    // @sace-calls map_item_spans
    pub fn offset_lines(&mut self, delta: u32) {
        if delta == 0 {
            return;
        }
        for item in &mut self.items {
            map_item_spans(item, &mut |span| {
                if span.line > 0 {
                    span.line = span.line.saturating_add(delta);
                }
            });
        }
    }

    /// Structural equality with every source [`Span`] ignored: the derived `PartialEq` of
    /// span-erased copies.
    // @sace-calls strip_spans
    #[must_use]
    pub fn eq_ignoring_spans(&self, other: &Self) -> bool {
        let (mut a, mut b) = (self.clone(), other.clone());
        a.strip_spans();
        b.strip_spans();
        a == b
    }
}

// @sace-calls map_fields_spans
// @sace-calls map_sig_spans
// @sace-calls map_params_spans
// @sace-calls map_body_spans
// @sace-calls map_expr_spans
fn map_item_spans(item: &mut Item, f: &mut impl FnMut(&mut Span)) {
    match item {
        Item::Unit(UnitDecl { name: _, type_params: _, is_must: _, is_derived: _, is_affine: _, base, delta, namespace: _, visibility: _, span }) => {
            f(span);
            map_type_spans(base, f);
            if let Some(d) = delta {
                map_type_spans(d, f);
            }
        }
        Item::TypeAlias(crate::ast::TypeAliasDecl { name: _, type_params: _, base, predicate, namespace: _, visibility: _, span }) => {
            f(span);
            map_type_spans(base, f);
            if let Some(pred) = predicate {
                map_expr_spans(pred, f);
            }
        }
        Item::Record(RecordDecl { name: _, is_must: _, is_compact: _, is_c_layout: _, is_gpu_layout: _, align: _, type_params: _, fields, invariants, namespace: _, visibility: _, span }) => {
            f(span);
            map_fields_spans(fields, f);
            for (expr, sp) in invariants {
                f(sp);
                map_expr_spans(expr, f);
            }
        }
        Item::Choice(ChoiceDecl { name: _, is_must: _, is_ghost: _, type_params: _, variants, namespace: _, visibility: _, span }) => {
            f(span);
            for ChoiceVariant { name: _, fields, span } in variants {
                f(span);
                map_fields_spans(fields, f);
            }
        }
        Item::Fn(FnDecl { sig, export_name: _, contracts, guarantees, body, target_overrides }) => {
            map_sig_spans(sig, f);
            for ContractClause::Requires(expr, span)
                | ContractClause::Ensures(expr, span)
                | ContractClause::Decreases(expr, span) in contracts {
                f(span);
                map_expr_spans(expr, f);
            }
            for GuaranteeClause { items, span } in guarantees {
                f(span);
                for GuaranteeItem { kind: _, span } in items {
                    f(span);
                }
            }
            map_body_spans(body, f);
            for ov in target_overrides {
                f(&mut ov.span);
                map_body_spans(&mut ov.body, f);
            }
        }
        Item::ExternFn(sig) => map_sig_spans(sig, f),
        Item::Test(TestDecl { name: _, effects: _, body, namespace: _, span }) => {
            f(span);
            map_body_spans(body, f);
        }
        Item::Law(LawDecl { name: _, params, clauses, proof: _, namespace: _, span }) => {
            f(span);
            map_params_spans(params, f);
            for LawClause::Requires(value, span)
            | LawClause::Let { name: _, ty: _, value, span }
            | LawClause::Ensures(value, span) in clauses
            {
                f(span);
                map_expr_spans(value, f);
            }
        }
        Item::Use(UseDecl { namespace: _, path: _, alias: _, name: _, span }) => f(span),
        Item::Global(GlobalDecl { name: _, is_thread_local: _, ty, value, namespace: _, visibility: _, span }) => {
            f(span);
            map_type_spans(ty, f);
            map_expr_spans(value, f);
        }
        Item::Const(ConstDecl { name: _, ty, value, namespace: _, visibility: _, span }) => {
            f(span);
            if let Some(ty) = ty { map_type_spans(ty, f); }
            map_expr_spans(value, f);
        }
        Item::Flags(FlagsDecl { name: _, backing, members, namespace: _, visibility: _, span }) => {
            f(span);
            if let Some(ty) = backing { map_type_spans(ty, f); }
            for FlagMember { name: _, value, span } in members {
                f(span);
                map_expr_spans(value, f);
            }
        }
    }
}

// @sace-calls map_params_spans
// @sace-calls map_expr_spans
fn map_type_spans(ty: &mut TypeExpr, f: &mut impl FnMut(&mut Span)) {
    match ty {
        TypeExpr::Named(_) | TypeExpr::IntLit(_) => {}
        TypeExpr::Generic { args, .. } => args.iter_mut().for_each(|a| map_type_spans(a, f)),
        TypeExpr::Array { elem, .. } => map_type_spans(elem, f),
        TypeExpr::Binary { lhs, rhs, .. } => {
            map_type_spans(lhs, f);
            map_type_spans(rhs, f);
        }
        TypeExpr::Group(inner) => map_type_spans(inner, f),
        TypeExpr::Fn { params, ret, contracts, .. } => {
            params.iter_mut().for_each(|p| map_type_spans(&mut p.ty, f));
            map_type_spans(ret, f);
            for ContractClause::Requires(e, sp)
                | ContractClause::Ensures(e, sp)
                | ContractClause::Decreases(e, sp) in &mut contracts.0
            {
                f(sp);
                map_expr_spans(e, f);
            }
        }
    }
}

// @sace-calls map_type_spans
fn map_sig_spans(sig: &mut FnSig, f: &mut impl FnMut(&mut Span)) {
    let FnSig { name: _, is_unsafe: _, is_ghost: _, gpu_stage: _, link_name: _, type_params: _, params, ret, effects: _, namespace: _, visibility: _, span } = sig;
    f(span);
    map_params_spans(params, f);
    map_type_spans(ret, f);
}

// @sace-calls map_expr_spans
// @sace-calls map_type_spans
fn map_params_spans(params: &mut [Param], f: &mut impl FnMut(&mut Span)) {
    for Param { mode: _, name: _, ty, default, span } in params {
        f(span);
        map_type_spans(ty, f);
        if let Some(expr) = default {
            map_expr_spans(expr, f);
        }
    }
}

// @sace-calls map_type_spans
fn map_fields_spans(fields: &mut [Field], f: &mut impl FnMut(&mut Span)) {
    for Field { name: _, ty, is_private: _, is_ghost: _, span } in fields {
        f(span);
        map_type_spans(ty, f);
    }
}

// @sace-calls map_stmt_spans
fn map_body_spans(body: &mut [Stmt], f: &mut impl FnMut(&mut Span)) {
    for stmt in body {
        map_stmt_spans(stmt, f);
    }
}

// @sace-calls map_body_spans
// @sace-calls map_expr_spans
fn map_arms_spans(arms: &mut [MatchArm], f: &mut impl FnMut(&mut Span)) {
    for MatchArm { pattern: _, guard, body, span } in arms {
        f(span);
        if let Some(g) = guard { map_expr_spans(g, f); }
        map_body_spans(body, f);
    }
}

// @sace-calls map_expr_spans
fn map_args_spans(args: &mut [CallArg], f: &mut impl FnMut(&mut Span)) {
    for CallArg { mode: _, name: _, expr, span } in args {
        f(span);
        map_expr_spans(expr, f);
    }
}

// @sace-calls map_expr_spans
// @sace-calls map_body_spans
// @sace-calls map_arms_spans
fn map_stmt_spans(stmt: &mut Stmt, f: &mut impl FnMut(&mut Span)) {
    match stmt {
        Stmt::Let { mutable: _, is_take: _, name: _, ty, value: expr, span } => {
            f(span);
            if let Some(ty) = ty { map_type_spans(ty, f); }
            map_expr_spans(expr, f);
        }
        Stmt::Expr { expr, span } => {
            f(span);
            map_expr_spans(expr, f);
        }
        Stmt::Assign { target, value, span } => {
            f(span);
            map_expr_spans(target, f);
            map_expr_spans(value, f);
        }
        Stmt::If { cond, then_body, else_body, span }
        | Stmt::IfLet { pattern: _, scrutinee: cond, then_body, else_body, span } => {
            f(span);
            map_expr_spans(cond, f);
            map_body_spans(then_body, f);
            map_body_spans(else_body, f);
        }
        Stmt::While { cond, body, span } => {
            f(span);
            map_expr_spans(cond, f);
            map_body_spans(body, f);
        }
        Stmt::ForRange { var: _, start, end, inclusive: _, body, span } => {
            f(span);
            map_expr_spans(start, f);
            map_expr_spans(end, f);
            map_body_spans(body, f);
        }
        Stmt::ForEach { var: _, iter, body, span } => {
            f(span);
            map_expr_spans(iter, f);
            map_body_spans(body, f);
        }
        Stmt::Defer { is_block: _, body, span } | Stmt::Unsafe { body, span } => {
            f(span);
            map_body_spans(body, f);
        }
        Stmt::Fiber(FiberStmt { kind: _, arms, span }) => {
            f(span);
            for FiberArm { wait: _, args, binding: _, body, span } in arms {
                f(span);
                map_args_spans(args, f);
                map_body_spans(body, f);
            }
        }
        Stmt::Break(span) | Stmt::Continue(span) => f(span),
        Stmt::Match { scrutinee, arms, span } => {
            f(span);
            map_expr_spans(scrutinee, f);
            map_arms_spans(arms, f);
        }
        Stmt::Return { value, span } => {
            f(span);
            if let Some(value) = value {
                map_expr_spans(value, f);
            }
        }
    }
}

// @sace-calls map_expr_spans
// @sace-calls map_args_spans
// @sace-calls map_body_spans
// @sace-calls map_arms_spans
// @sace-calls map_params_spans
fn map_expr_spans(expr: &mut Expr, f: &mut impl FnMut(&mut Span)) {
    match expr {
        Expr::IntLit(_, span)
        | Expr::FloatLit(_, _, span)
        | Expr::BoolLit(_, span)
        | Expr::StrLit(_, span)
        | Expr::Var(_, span) => {
            f(span);
        }
        Expr::GenericValue { name: _, type_args, span } => {
            f(span);
            type_args.iter_mut().for_each(|t| map_type_spans(t, f));
        }
        Expr::Cast { expr: inner, ty, span } => {
            f(span);
            map_expr_spans(inner, f);
            map_type_spans(ty, f);
        }
        Expr::UnitWrap { expr: inner, unit: _, span }
        | Expr::Unary { op: _, expr: inner, span }
        | Expr::FieldAccess { base: inner, field: _, span }
        | Expr::Old { expr: inner, span }
        | Expr::Try { expr: inner, span } => {
            f(span);
            map_expr_spans(inner, f);
        }
        Expr::Binary { op: _, lhs, rhs, span } => {
            f(span);
            map_expr_spans(lhs, f);
            map_expr_spans(rhs, f);
        }
        Expr::ChainedCmp { ops: _, operands, span } => {
            f(span);
            for operand in operands {
                map_expr_spans(operand, f);
            }
        }
        Expr::Call { callee: _, args, span, type_args } => {
            f(span);
            type_args.iter_mut().for_each(|t| map_type_spans(t, f));
            map_args_spans(args, f);
        }
        Expr::MethodCall { receiver: callee, method: _, args, span } | Expr::CallExpr { callee, args, span } => {
            f(span);
            map_expr_spans(callee, f);
            map_args_spans(args, f);
        }
        Expr::If { cond, then_body, else_body, span }
        | Expr::IfLet { pattern: _, scrutinee: cond, then_body, else_body, span } => {
            f(span);
            map_expr_spans(cond, f);
            map_body_spans(then_body, f);
            map_body_spans(else_body, f);
        }
        Expr::Match { scrutinee, arms, span } => {
            f(span);
            map_expr_spans(scrutinee, f);
            map_arms_spans(arms, f);
        }
        Expr::ArrayLit { elements, span, repeat: _ } => {
            f(span);
            for element in elements {
                map_expr_spans(element, f);
            }
        }
        Expr::Closure { params, ret_type, effects: _, body, span } => {
            f(span);
            map_params_spans(params, f);
            map_type_spans(ret_type, f);
            map_body_spans(body, f);
        }
        Expr::Unsafe { body, span } => {
            f(span);
            map_body_spans(body, f);
        }
    }
}

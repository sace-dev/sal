//! Span erasure. Two parses of one program differ only in their source [`Span`]s when its text
//! moves (`sal fmt` re-indents, joins and splits lines), so [`Module::eq_ignoring_spans`] is the
//! structural "same program" test. Every match and destructuring below names every variant and
//! every field (no `..`, no `_` arm), so a new AST node or `Span` field fails to compile until it
//! is erased here too.

use super::{
    CallArg, ChoiceDecl, ChoiceVariant, ContractClause, Expr, Field, FnDecl, FnSig, InterfaceDecl, Item, LawClause,
    LawDecl, MatchArm, Module, Param, RecordDecl, Span, Stmt, TestDecl, UnitDecl,
};

const ZERO: Span = Span::new(0, 0);

impl Module {
    /// Sets every source [`Span`] in the module to `0:0`.
    // @sace-calls strip_item
    pub fn strip_spans(&mut self) {
        for item in &mut self.items {
            strip_item(item);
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

// @sace-calls strip_fields
// @sace-calls strip_sig
// @sace-calls strip_params
// @sace-calls strip_body
// @sace-calls strip_expr
fn strip_item(item: &mut Item) {
    match item {
        Item::Unit(UnitDecl { name: _, base: _, namespace: _, visibility: _, span }) => *span = ZERO,
        Item::Record(RecordDecl { name: _, is_must: _, type_params: _, fields, namespace: _, visibility: _, span }) => {
            *span = ZERO;
            strip_fields(fields);
        }
        Item::Choice(ChoiceDecl { name: _, type_params: _, variants, namespace: _, visibility: _, span }) => {
            *span = ZERO;
            for ChoiceVariant { name: _, fields, span } in variants {
                *span = ZERO;
                strip_fields(fields);
            }
        }
        Item::Interface(InterfaceDecl { name: _, methods, namespace: _, visibility: _, span }) => {
            *span = ZERO;
            for sig in methods {
                strip_sig(sig);
            }
        }
        Item::Fn(FnDecl { sig, contracts, body }) => {
            strip_sig(sig);
            for ContractClause::Requires(expr, span) | ContractClause::Ensures(expr, span) in contracts {
                *span = ZERO;
                strip_expr(expr);
            }
            strip_body(body);
        }
        Item::ExternFn(sig) => strip_sig(sig),
        Item::Test(TestDecl { name: _, effects: _, body, namespace: _, span }) => {
            *span = ZERO;
            strip_body(body);
        }
        Item::Law(LawDecl { name: _, params, clauses, proof: _, namespace: _, span }) => {
            *span = ZERO;
            strip_params(params);
            for LawClause::Requires(value, span) | LawClause::Let { name: _, ty: _, value, span } | LawClause::Ensures(value, span) in clauses {
                *span = ZERO;
                strip_expr(value);
            }
        }
    }
}

// @sace-calls strip_params
fn strip_sig(sig: &mut FnSig) {
    let FnSig { name: _, type_params: _, params, ret: _, effects: _, namespace: _, visibility: _, span } = sig;
    *span = ZERO;
    strip_params(params);
}

fn strip_params(params: &mut [Param]) {
    for Param { mode: _, name: _, ty: _, span } in params {
        *span = ZERO;
    }
}

fn strip_fields(fields: &mut [Field]) {
    for Field { name: _, ty: _, span } in fields {
        *span = ZERO;
    }
}

// @sace-calls strip_stmt
fn strip_body(body: &mut [Stmt]) {
    for stmt in body {
        strip_stmt(stmt);
    }
}

// @sace-calls strip_body
fn strip_arms(arms: &mut [MatchArm]) {
    for MatchArm { pattern: _, body, span } in arms {
        *span = ZERO;
        strip_body(body);
    }
}

// @sace-calls strip_expr
fn strip_args(args: &mut [CallArg]) {
    for CallArg { mode: _, name: _, expr, span } in args {
        *span = ZERO;
        strip_expr(expr);
    }
}

// @sace-calls strip_expr
// @sace-calls strip_body
// @sace-calls strip_arms
fn strip_stmt(stmt: &mut Stmt) {
    match stmt {
        Stmt::Let { mutable: _, name: _, ty: _, value: expr, span } | Stmt::Expr { expr, span } => {
            *span = ZERO;
            strip_expr(expr);
        }
        Stmt::Assign { target, value, span } => {
            *span = ZERO;
            strip_expr(target);
            strip_expr(value);
        }
        Stmt::If { cond, then_body, else_body, span } => {
            *span = ZERO;
            strip_expr(cond);
            strip_body(then_body);
            strip_body(else_body);
        }
        Stmt::While { cond, body, span } => {
            *span = ZERO;
            strip_expr(cond);
            strip_body(body);
        }
        Stmt::ForRange { var: _, start, end, body, span } => {
            *span = ZERO;
            strip_expr(start);
            strip_expr(end);
            strip_body(body);
        }
        Stmt::Defer { body, span } => {
            *span = ZERO;
            strip_body(body);
        }
        Stmt::Break(span) | Stmt::Continue(span) => *span = ZERO,
        Stmt::Match { scrutinee, arms, span } => {
            *span = ZERO;
            strip_expr(scrutinee);
            strip_arms(arms);
        }
        Stmt::Return { value, span } => {
            *span = ZERO;
            if let Some(value) = value {
                strip_expr(value);
            }
        }
    }
}

// @sace-calls strip_expr
// @sace-calls strip_args
// @sace-calls strip_body
// @sace-calls strip_arms
// @sace-calls strip_params
fn strip_expr(expr: &mut Expr) {
    match expr {
        Expr::IntLit(_, span) | Expr::FloatLit(_, _, span) | Expr::BoolLit(_, span) | Expr::StrLit(_, span) | Expr::Var(_, span) => {
            *span = ZERO;
        }
        Expr::UnitWrap { expr: inner, unit: _, span }
        | Expr::Cast { expr: inner, ty: _, span }
        | Expr::Unary { op: _, expr: inner, span }
        | Expr::FieldAccess { base: inner, field: _, span }
        | Expr::Old { expr: inner, span }
        | Expr::Try { expr: inner, span } => {
            *span = ZERO;
            strip_expr(inner);
        }
        Expr::Binary { op: _, lhs, rhs, span } => {
            *span = ZERO;
            strip_expr(lhs);
            strip_expr(rhs);
        }
        Expr::Call { callee: _, args, span, type_args: _ } => {
            *span = ZERO;
            strip_args(args);
        }
        Expr::MethodCall { receiver: callee, method: _, args, span } | Expr::CallExpr { callee, args, span } => {
            *span = ZERO;
            strip_expr(callee);
            strip_args(args);
        }
        Expr::If { cond, then_body, else_body, span } => {
            *span = ZERO;
            strip_expr(cond);
            strip_body(then_body);
            strip_body(else_body);
        }
        Expr::Match { scrutinee, arms, span } => {
            *span = ZERO;
            strip_expr(scrutinee);
            strip_arms(arms);
        }
        Expr::ArrayLit { elements, span, repeat: _ } => {
            *span = ZERO;
            for element in elements {
                strip_expr(element);
            }
        }
        Expr::Closure { params, ret_type: _, effects: _, body, span } => {
            *span = ZERO;
            strip_params(params);
            strip_body(body);
        }
    }
}

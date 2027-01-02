//! Exhaustive, allocation-free immutable AST child walkers.
//!
//! Every `match` below names every variant explicitly (no `_` arm) so a newly added
//! `Item`, `Stmt`, or `Expr` variant fails to compile here first and every passive
//! pass automatically traverses it.

use super::{Expr, FnDecl, FnSig, Item, Stmt, TypeExpr};

/// One direct structural child of a [`Stmt`] or [`Expr`].
#[derive(Clone, Copy)]
pub enum AstChild<'a> {
    Expr(&'a Expr),
    Block(&'a [Stmt]),
}

impl Stmt {
    /// Visits every direct sub-expression and nested statement block of `self` in source
    /// order, without heap allocation. Scope-sensitive callers should match binding
    /// variants (`Let`, `ForRange`, `Match`) first and delegate the rest here.
    pub fn visit_children<'a>(&'a self, mut visit: impl FnMut(AstChild<'a>)) {
        match self {
            Self::Let { value: e, .. }
            | Self::Expr { expr: e, .. }
            | Self::Return { value: Some(e), .. } => visit(AstChild::Expr(e)),
            Self::Assign { target, value, .. } => {
                visit(AstChild::Expr(target));
                visit(AstChild::Expr(value));
            }
            Self::If { cond, then_body, else_body, .. }
            | Self::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                visit(AstChild::Expr(cond));
                visit(AstChild::Block(then_body));
                visit(AstChild::Block(else_body));
            }
            Self::While { cond, body, .. } => {
                visit(AstChild::Expr(cond));
                visit(AstChild::Block(body));
            }
            Self::ForRange { start, end, body, .. } => {
                visit(AstChild::Expr(start));
                visit(AstChild::Expr(end));
                visit(AstChild::Block(body));
            }
            Self::ForEach { iter, body, .. } => {
                visit(AstChild::Expr(iter));
                visit(AstChild::Block(body));
            }
            Self::Match { scrutinee, arms, .. } => {
                visit(AstChild::Expr(scrutinee));
                for arm in arms {
                    if let Some(guard) = &arm.guard { visit(AstChild::Expr(guard)); }
                    visit(AstChild::Block(&arm.body));
                }
            }
            Self::Defer { body, .. } | Self::Unsafe { body, .. } => visit(AstChild::Block(body)),
            Self::Fiber(fiber) => {
                for arm in &fiber.arms {
                    for arg in &arm.args {
                        visit(AstChild::Expr(&arg.expr));
                    }
                    visit(AstChild::Block(&arm.body));
                }
            }
            Self::Return { value: None, .. } | Self::Break(_) | Self::Continue(_) => {}
        }
    }
}

impl Expr {
    /// Visits every direct sub-expression and branch block of `self` in source order,
    /// stopping at [`Expr::Closure`] boundaries (callers handle closure scopes explicitly).
    pub fn visit_children<'a>(&'a self, mut visit: impl FnMut(AstChild<'a>)) {
        match self {
            Self::UnitWrap { expr: e, .. }
            | Self::Cast { expr: e, .. }
            | Self::Unary { expr: e, .. }
            | Self::FieldAccess { base: e, .. }
            | Self::Old { expr: e, .. }
            | Self::Try { expr: e, .. } => visit(AstChild::Expr(e)),
            Self::Binary { lhs, rhs, .. } => {
                visit(AstChild::Expr(lhs));
                visit(AstChild::Expr(rhs));
            }
            Self::ChainedCmp { operands, .. } => {
                for operand in operands {
                    visit(AstChild::Expr(operand));
                }
            }
            Self::Call { args, .. } => {
                for a in args {
                    visit(AstChild::Expr(&a.expr));
                }
            }
            Self::MethodCall { receiver, args, .. } | Self::CallExpr { callee: receiver, args, .. } => {
                visit(AstChild::Expr(receiver));
                for a in args {
                    visit(AstChild::Expr(&a.expr));
                }
            }
            Self::If { cond, then_body, else_body, .. }
            | Self::IfLet { scrutinee: cond, then_body, else_body, .. } => {
                visit(AstChild::Expr(cond));
                visit(AstChild::Block(then_body));
                visit(AstChild::Block(else_body));
            }
            Self::Match { scrutinee, arms, .. } => {
                visit(AstChild::Expr(scrutinee));
                for arm in arms {
                    if let Some(guard) = &arm.guard { visit(AstChild::Expr(guard)); }
                    visit(AstChild::Block(&arm.body));
                }
            }
            Self::ArrayLit { elements, .. } => {
                for e in elements {
                    visit(AstChild::Expr(e));
                }
            }
            Self::Unsafe { body, .. } => visit(AstChild::Block(body)),
            Self::IntLit(..)
            | Self::FloatLit(..)
            | Self::BoolLit(..)
            | Self::StrLit(..)
            | Self::Var(..)
            | Self::GenericValue { .. }
            | Self::Closure { .. } => {}
        }
    }
}

fn visit_sig_types<'a>(sig: &'a FnSig, visit: &mut impl FnMut(&'a TypeExpr)) {
    for p in &sig.params {
        visit(&p.ty);
    }
    visit(&sig.ret);
}

impl Item {
    /// Visits every [`TypeExpr`] written in `self`'s declared signature surface
    /// (unit base, record/variant fields, function/extern signatures; never bodies).
    pub fn visit_signature_types<'a>(&'a self, mut visit: impl FnMut(&'a TypeExpr)) {
        match self {
            Self::Unit(u) => {
                visit(&u.base);
                if let Some(delta) = &u.delta {
                    visit(delta);
                }
            }
            Self::TypeAlias(t) => visit(&t.base),
            Self::Record(r) => {
                for f in &r.fields {
                    visit(&f.ty);
                }
            }
            Self::Choice(c) => {
                for f in c.variants.iter().flat_map(|v| &v.fields) {
                    visit(&f.ty);
                }
            }
            Self::Fn(f) => visit_sig_types(&f.sig, &mut visit),
            Self::ExternFn(sig) => visit_sig_types(sig, &mut visit),
            Self::Global(g) => visit(&g.ty),
            Self::Const(c) => { if let Some(ty) = &c.ty { visit(ty); } }
            Self::Flags(f) => { if let Some(ty) = &f.backing { visit(ty); } }
            Self::Test(_) | Self::Law(_) | Self::Use(_) => {}
        }
    }
}

impl FnDecl {
    /// Visits the `default` body followed by every `target(...)` override body in source order.
    pub fn visit_bodies<'a>(&'a self, mut visit: impl FnMut(&'a [Stmt])) {
        visit(&self.body);
        for ov in &self.target_overrides {
            visit(&ov.body);
        }
    }
}

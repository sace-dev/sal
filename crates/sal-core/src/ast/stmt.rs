use super::expr::Expr;
use super::fiber::FiberStmt;
use super::types::{Span, TypeExpr};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum ContractClause {
    Requires(Expr, Span),
    Ensures(Expr, Span),
    Decreases(Expr, Span),
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Stmt {
    Let {
        mutable: bool,
        name: String,
        ty: Option<TypeExpr>,
        value: Expr,
        span: Span,
    },
    Assign {
        target: Expr,
        value: Expr,
        span: Span,
    },
    If {
        cond: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    While {
        cond: Expr,
        body: Vec<Stmt>,
        span: Span,
    },
    /// `for var in start..end ... end`: half-open integer range with an immutable loop variable.
    ForRange {
        var: String,
        start: Expr,
        end: Expr,
        body: Vec<Stmt>,
        span: Span,
    },
    /// `for var in collection ... end`: iterate over `Array<T, N>`, `List<T>`, or `Slice<T>`.
    ForEach {
        var: String,
        iter: Expr,
        body: Vec<Stmt>,
        span: Span,
    },
    /// `defer <stmt>`: runs on any exit of the enclosing lexical block in LIFO order.
    Defer {
        body: Vec<Stmt>,
        span: Span,
    },
    /// `unsafe do ... end`: unchecked block.
    Unsafe {
        body: Vec<Stmt>,
        span: Span,
    },
    /// `scope`, `spawn` or `select`.
    Fiber(FiberStmt),
    Break(Span),
    Continue(Span),
    Match {
        scrutinee: Expr,
        arms: Vec<MatchArm>,
        span: Span,
    },
    Return {
        value: Option<Expr>,
        span: Span,
    },
    Expr {
        expr: Expr,
        span: Span,
    },
}

impl Stmt {
    #[must_use]
    pub fn span(&self) -> Span {
        match self {
            Self::Let { span, .. }
            | Self::Assign { span, .. }
            | Self::If { span, .. }
            | Self::While { span, .. }
            | Self::ForRange { span, .. }
            | Self::ForEach { span, .. }
            | Self::Defer { span, .. }
            | Self::Unsafe { span, .. }
            | Self::Match { span, .. }
            | Self::Return { span, .. }
            | Self::Expr { span, .. }
            | Self::Break(span)
            | Self::Continue(span) => *span,
            Self::Fiber(fiber) => fiber.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct MatchArm {
    pub pattern: Pattern,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pattern {
    Wildcard,
    Variant {
        name: String,
        bindings: Vec<String>,
    },
    Int(i128),
    /// Positive magnitude above `i128::MAX`, distinct from a negative pattern.
    UInt128(u128),
    Bool(bool),
}

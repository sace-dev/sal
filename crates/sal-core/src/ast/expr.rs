use super::stmt::{MatchArm, Pattern, Stmt};
use super::types::{EffectSet, Param, ParamMode, Span, TypeExpr};
use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    /// `a implies b`: `not a or b` (short-circuit; desugared by monomorphization).
    Implies,
}

impl BinOp {
    /// True for the integer-only bitwise and shift operators.
    #[must_use]
    pub const fn is_bitwise(self) -> bool {
        matches!(self, Self::BitAnd | Self::BitOr | Self::BitXor | Self::Shl | Self::Shr)
    }

    /// True for comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`) that can chain.
    #[must_use]
    pub const fn is_comparison(self) -> bool {
        matches!(self, Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge)
    }
}

impl fmt::Display for BinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Lt => "<",
            Self::Le => "<=",
            Self::Gt => ">",
            Self::Ge => ">=",
            Self::And => "and",
            Self::Or => "or",
            Self::BitAnd => "&",
            Self::BitOr => "|",
            Self::BitXor => "^",
            Self::Shl => "<<",
            Self::Shr => ">>",
            Self::Implies => "implies",
        };
        write!(f, "{s}")
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct CallArg {
    pub mode: ParamMode,
    pub name: Option<String>,
    pub expr: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum Expr {
    IntLit(i128, Span),
    FloatLit(f64, String, Span),
    BoolLit(bool, Span),
    StrLit(String, Span),
    Var(String, Span),
    /// Explicitly instantiated generic function value (`id<Int>`, `ns::first<Int, String>`).
    GenericValue {
        name: String,
        type_args: Vec<TypeExpr>,
        span: Span,
    },
    UnitWrap {
        expr: Box<Expr>,
        unit: String,
        span: Span,
    },
    Cast {
        expr: Box<Expr>,
        ty: TypeExpr,
        span: Span,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
        span: Span,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        span: Span,
    },
    /// Chained comparison (`0 <= x < n`, `a < b <= c < d`, `a == b == c`): `ops.len() >= 2`
    /// and `operands.len() == ops.len() + 1`.
    ChainedCmp {
        ops: Vec<BinOp>,
        operands: Vec<Expr>,
        span: Span,
    },
    FieldAccess {
        base: Box<Expr>,
        field: String,
        span: Span,
    },
    Call {
        callee: String,
        args: Vec<CallArg>,
        span: Span,
        /// Explicit call or constructor type arguments (`f<Int32>(x)`, `Box<Int32>(value: 1)`).
        #[serde(default)]
        type_args: Vec<TypeExpr>,
    },
    MethodCall {
        receiver: Box<Expr>,
        method: String,
        args: Vec<CallArg>,
        span: Span,
    },
    Old {
        expr: Box<Expr>,
        span: Span,
    },
    Try {
        expr: Box<Expr>,
        span: Span,
    },
    /// Expression-valued `if`: each branch ends in a value `Stmt::Expr` or diverges.
    If {
        cond: Box<Expr>,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    /// Expression-valued `if let Pattern = Expr ... else ... end`.
    IfLet {
        pattern: Box<Pattern>,
        scrutinee: Box<Expr>,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    /// Expression-valued exhaustive `match`.
    Match {
        scrutinee: Box<Expr>,
        arms: Vec<MatchArm>,
        span: Span,
    },
    /// Fixed-size array literal `[e0, e1, ...]`, or `[value; count]` when `repeat` is set:
    /// `elements` then holds the single `value`, evaluated once and copied `count` times.
    ArrayLit {
        elements: Vec<Expr>,
        span: Span,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        repeat: Option<usize>,
    },
    /// Anonymous checked closure: `function(a: T, ...) returns R [effects [...]] do ... end`.
    /// `ret_type` and `effects` are boxed so `Expr` stays 80 bytes (parser recursion depth).
    Closure {
        params: Vec<Param>,
        ret_type: Box<TypeExpr>,
        effects: Box<EffectSet>,
        body: Vec<Stmt>,
        span: Span,
    },
    /// Indirect call through an arbitrary closure-valued expression (`makeAdder(1)(2)`, `r.cb(x)`).
    CallExpr {
        callee: Box<Expr>,
        args: Vec<CallArg>,
        span: Span,
    },
    /// Expression-valued `unsafe do ... end`.
    Unsafe {
        body: Vec<Stmt>,
        span: Span,
    },
}

/// One step of an indexed arraySet destination, in source order.
#[derive(Clone, Copy)]
pub enum ArrayProjection<'a> {
    Field(&'a str),
    Index(&'a CallArg),
}

impl Expr {
    /// Split only arraySet places, without treating an ordinary arrayGet result
    /// as a borrowable place for other calls or assignments.
    #[must_use]
    pub fn array_place(&self) -> (&Self, Vec<ArrayProjection<'_>>) {
        let mut base = self;
        let mut path = Vec::new();
        loop {
            match base {
                Self::FieldAccess { base: parent, field, .. } => {
                    path.push(ArrayProjection::Field(field));
                    base = parent;
                }
                Self::Call { callee, args, .. } if callee == "arrayGet" => {
                    let [parent, index] = args.as_slice() else { break };
                    path.push(ArrayProjection::Index(index));
                    base = &parent.expr;
                }
                _ => break,
            }
        }
        path.reverse();
        (base, path)
    }

    pub fn span(&self) -> Span {
        match self {
            Self::IntLit(_, s)
            | Self::FloatLit(_, _, s)
            | Self::BoolLit(_, s)
            | Self::StrLit(_, s)
            | Self::Var(_, s)
            | Self::GenericValue { span: s, .. }
            | Self::UnitWrap { span: s, .. }
            | Self::Cast { span: s, .. }
            | Self::Unary { span: s, .. }
            | Self::Binary { span: s, .. }
            | Self::ChainedCmp { span: s, .. }
            | Self::FieldAccess { span: s, .. }
            | Self::Call { span: s, .. }
            | Self::MethodCall { span: s, .. }
            | Self::Old { span: s, .. }
            | Self::Try { span: s, .. }
            | Self::If { span: s, .. }
            | Self::IfLet { span: s, .. }
            | Self::Match { span: s, .. }
            | Self::ArrayLit { span: s, .. }
            | Self::Closure { span: s, .. }
            | Self::CallExpr { span: s, .. }
            | Self::Unsafe { span: s, .. } => *s,
        }
    }

    /// Root variable name if this expression is a place (`x`, `x.a`, `x.a.b`).
    pub fn root_var(&self) -> Option<&str> {
        match self {
            Self::Var(name, _) => Some(name.as_str()),
            Self::FieldAccess { base, .. } => base.root_var(),
            _ => None,
        }
    }

    /// Segments of a place expression (`bank`, `bank.low`, `a.b.c`); `None` for other expressions.
    #[must_use]
    pub fn place_path(&self) -> Option<Vec<&str>> {
        match self {
            Self::Var(name, _) => Some(vec![name.as_str()]),
            Self::FieldAccess { base, field, .. } => {
                let mut path = base.place_path()?;
                path.push(field.as_str());
                Some(path)
            }
            _ => None,
        }
    }

    /// Value of a direct or negated integer literal, without evaluating arithmetic.
    #[must_use]
    pub fn integer_literal(&self) -> Option<i128> {
        match self {
            Self::IntLit(value, _) => Some(*value),
            Self::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => match expr.as_ref() {
                Self::IntLit(value, _) => value.checked_neg(),
                _ => None,
            },
            _ => None,
        }
    }

    /// True if this expression consists solely of untyped numeric literals and arithmetic.
    #[must_use]
    pub fn is_untyped_numeric(&self) -> bool {
        match self {
            Self::IntLit(_, _) | Self::FloatLit(_, _, _) => true,
            Self::Unary {
                op: UnaryOp::Neg,
                expr,
                ..
            } => expr.is_untyped_numeric(),
            Self::Binary {
                op: BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem,
                lhs,
                rhs,
                ..
            } => lhs.is_untyped_numeric() && rhs.is_untyped_numeric(),
            _ => false,
        }
    }
}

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
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        is_take: bool,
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
    /// `if let Pattern = Expr ... [else ...] end`.
    IfLet {
        pattern: Pattern,
        scrutinee: Expr,
        then_body: Vec<Stmt>,
        else_body: Vec<Stmt>,
        span: Span,
    },
    While {
        cond: Expr,
        body: Vec<Stmt>,
        span: Span,
    },
    /// `for var in start..end ... end` or `for var in start..=end ... end`.
    ForRange {
        var: String,
        start: Expr,
        end: Expr,
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        inclusive: bool,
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
    /// `defer <stmt>` or `defer do ... end`: runs on any exit of the enclosing lexical block in LIFO order.
    Defer {
        #[serde(default, skip_serializing_if = "std::ops::Not::not")]
        is_block: bool,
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
            | Self::IfLet { span, .. }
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
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub guard: Option<Expr>,
    pub body: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pattern {
    Wildcard,
    /// A variable binding inside a pattern (e.g. `x` in `Some(x)` or `case x if x > 0`).
    Binding(String),
    Variant {
        name: String,
        /// Recursive payload sub-patterns (`Variant(p1, p2, ...)` or `Choice::Variant(...)`).
        patterns: Vec<Pattern>,
    },
    Int(i128),
    /// Positive magnitude above `i128::MAX`, distinct from a negative pattern.
    UInt128(u128),
    Bool(bool),
    /// String literal pattern (`case "foo"`).
    Str(String),
    /// Integer range pattern (`0..10` or `0..=9`).
    Range {
        start: i128,
        end: i128,
        inclusive: bool,
    },
    /// Record pattern with named/punned fields (`Point(x: 0, y)` or `Point(x:, y: b)`).
    Record {
        name: String,
        fields: Vec<(String, Pattern)>,
    },
    /// Or-pattern (`p1 | p2`).
    Or(Vec<Pattern>),
}

impl Pattern {
    /// Appends every variable name bound by this pattern (excluding `_`), deduplicated in order.
    pub fn collect_bindings(&self, out: &mut Vec<String>) {
        match self {
            Self::Binding(name) => {
                if name != "_" && !out.contains(name) {
                    out.push(name.clone());
                }
            }
            Self::Variant { patterns, .. } | Self::Or(patterns) => {
                patterns.iter().for_each(|p| p.collect_bindings(out));
            }
            Self::Record { fields, .. } => {
                fields.iter().for_each(|(_, p)| p.collect_bindings(out));
            }
            Self::Wildcard | Self::Int(_) | Self::UInt128(_) | Self::Bool(_) | Self::Str(_) | Self::Range { .. } => {}
        }
    }

    /// Returns every variable name bound by this pattern (excluding `_`).
    #[must_use]
    pub fn bound_names(&self) -> Vec<String> {
        let mut out = Vec::new();
        self.collect_bindings(&mut out);
        out
    }

    /// Extracts flat binding names if every sub-pattern is `Binding(name)` or `Wildcard` (`"_"`).
    #[must_use]
    pub fn flat_variant_bindings(patterns: &[Self]) -> Option<Vec<String>> {
        patterns
            .iter()
            .map(|p| match p {
                Self::Binding(name) => Some(name.clone()),
                Self::Wildcard => Some("_".to_string()),
                _ => None,
            })
            .collect()
    }

    /// Builds a flat `Pattern::Variant` from string binding names (`"_"` -> `Wildcard`, else `Binding`).
    #[must_use]
    pub fn simple_variant(name: impl Into<String>, bindings: Vec<String>) -> Self {
        Self::Variant {
            name: name.into(),
            patterns: bindings
                .into_iter()
                .map(|b| if b == "_" { Self::Wildcard } else { Self::Binding(b) })
                .collect(),
        }
    }

    /// Visits every `Variant` name appearing anywhere in this pattern.
    pub fn visit_variants<'a>(&'a self, f: &mut impl FnMut(&'a str)) {
        match self {
            Self::Variant { name, patterns } => {
                f(name);
                patterns.iter().for_each(|p| p.visit_variants(f));
            }
            Self::Record { name, fields } => {
                f(name);
                fields.iter().for_each(|(_, p)| p.visit_variants(f));
            }
            Self::Or(patterns) => patterns.iter().for_each(|p| p.visit_variants(f)),
            _ => {}
        }
    }

    /// Visits every `Variant` name mutably (for namespace resolution / `use` expansion).
    pub fn visit_variants_mut(&mut self, f: &mut impl FnMut(&mut String)) {
        match self {
            Self::Variant { name, patterns } => {
                f(name);
                patterns.iter_mut().for_each(|p| p.visit_variants_mut(f));
            }
            Self::Record { name, fields } => {
                f(name);
                fields.iter_mut().for_each(|(_, p)| p.visit_variants_mut(f));
            }
            Self::Or(patterns) => patterns.iter_mut().for_each(|p| p.visit_variants_mut(f)),
            _ => {}
        }
    }

    /// Rewrites every `Binding(name)` inside this pattern using `f`.
    #[must_use]
    pub fn map_bindings(&self, f: &mut impl FnMut(&str) -> String) -> Self {
        match self {
            Self::Binding(b) => Self::Binding(f(b)),
            Self::Variant { name, patterns } => Self::Variant {
                name: name.clone(),
                patterns: patterns.iter().map(|p| p.map_bindings(f)).collect(),
            },
            Self::Record { name, fields } => Self::Record {
                name: name.clone(),
                fields: fields.iter().map(|(field, p)| (field.clone(), p.map_bindings(f))).collect(),
            },
            Self::Or(patterns) => Self::Or(patterns.iter().map(|p| p.map_bindings(f)).collect()),
            other => other.clone(),
        }
    }
}

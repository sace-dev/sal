use super::expr::Expr;
use super::stmt::ContractClause;
use std::cmp::Ordering;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// 1-based source location span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct Span {
    pub line: u32,
    pub col: u32,
}

impl Span {
    pub const fn new(line: u32, col: u32) -> Self {
        Self { line, col }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum ParamMode {
    Read,
    Edit,
    Take,
}

impl fmt::Display for ParamMode {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Read => write!(f, "read"),
            Self::Edit => write!(f, "edit"),
            Self::Take => write!(f, "take"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct Param {
    pub mode: ParamMode,
    pub name: String,
    pub ty: TypeExpr,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub default: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default, Serialize, Deserialize)]
pub struct EffectSet {
    pub effects: BTreeSet<String>,
}

impl EffectSet {
    pub fn none() -> Self {
        Self {
            effects: BTreeSet::new(),
        }
    }

        #[must_use]
    pub fn is_valid_effect(name: &str) -> bool {
        crate::builtins::effects::is_known_effect(name)
    }

    pub fn is_pure(&self) -> bool {
        self.effects.is_empty()
    }

    pub fn is_subset_of(&self, other: &Self) -> bool {
        self.effects.is_subset(&other.effects)
    }

    pub fn contains_any(&self, names: &[&str]) -> bool {
        names.iter().any(|n| self.effects.contains(*n))
    }
}

impl fmt::Display for EffectSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.effects.is_empty() {
            write!(f, "none")
        } else {
            write!(f, "[")?;
            for (i, e) in self.effects.iter().enumerate() {
                if i != 0 {
                    write!(f, ", ")?;
                }
                write!(f, "{e}")?;
            }
            write!(f, "]")
        }
    }
}

/// Binary operator in a type-level unit dimension or integer generic expression.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TypeBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Pow,
}

impl fmt::Display for TypeBinOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Add => "+",
            Self::Sub => "-",
            Self::Mul => "*",
            Self::Div => "/",
            Self::Rem => "%",
            Self::Pow => "^",
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TypeExpr {
    Named(String),
    Generic { name: String, args: Vec<TypeExpr> },
    Array { elem: Box<TypeExpr>, size: usize },
    /// Integer literal in type-argument or unit-exponent position (`Matrix<3, 4, Float64>`, `Meters^2`).
    IntLit(i128),
    /// Binary unit-dimension or integer generic expression (`Meters / Seconds^2`, `rows * cols`, `n + 1`).
    Binary {
        op: TypeBinOp,
        lhs: Box<TypeExpr>,
        rhs: Box<TypeExpr>,
    },
    /// Parenthesized unit-dimension or integer generic expression (`(Meters / Seconds)`).
    Group(Box<TypeExpr>),
    /// Checked closure / function-value type: `Fn([mode] [name:] T, ...) returns R [effects ...] [requires ...] [ensures ...]`.
    Fn {
        params: Vec<FnParamType>,
        ret: Box<TypeExpr>,
        /// Boxed so `TypeExpr` stays compact (deep parser recursion is stack-bound).
        effects: Box<EffectSet>,
        /// True for a single-use linear closure (captures a `must` value by `take`).
        #[serde(default)]
        once: bool,
        /// Optional `requires` / `ensures` contract clauses attached to the function type.
        #[serde(default, skip_serializing_if = "FnTypeContracts::is_empty")]
        contracts: Box<FnTypeContracts>,
    },
}

impl TypeExpr {
    pub fn named(name: impl Into<String>) -> Self {
        Self::Named(name.into())
    }

    pub fn unit() -> Self {
        Self::Named("Unit".to_string())
    }

    pub fn is_secret(&self) -> bool {
        matches!(self, Self::Generic { name, .. } if name == "Secret")
    }

    /// A Gleam-style opaque type parameter: a bare lowercase name (`a`, `elem`).
    #[must_use]
    pub fn is_type_param(&self) -> bool {
        matches!(self, Self::Named(name) if is_type_param_name(name))
    }

    /// Replaces every type parameter bound in `subst`; unbound names are kept.
    #[must_use]
    pub fn substitute(&self, subst: &BTreeMap<String, Self>) -> Self {
        match self {
            Self::Named(name) => subst.get(name).cloned().unwrap_or_else(|| self.clone()),
            Self::Generic { name, args } => Self::Generic {
                name: name.clone(),
                args: args.iter().map(|arg| arg.substitute(subst)).collect(),
            },
            Self::Array { elem, size } => Self::Array { elem: Box::new(elem.substitute(subst)), size: *size },
            Self::IntLit(n) => Self::IntLit(*n),
            Self::Binary { op, lhs, rhs } => Self::Binary {
                op: *op,
                lhs: Box::new(lhs.substitute(subst)),
                rhs: Box::new(rhs.substitute(subst)),
            },
            Self::Group(inner) => Self::Group(Box::new(inner.substitute(subst))),
            Self::Fn { params, ret, effects, once, contracts } => Self::Fn {
                params: params.iter().map(|p| FnParamType { mode: p.mode, name: p.name.clone(), ty: p.ty.substitute(subst) }).collect(),
                ret: Box::new(ret.substitute(subst)),
                effects: effects.clone(),
                once: *once,
                contracts: contracts.clone(),
            },
        }
    }

    /// Appends lowercase type-parameter names in order of first appearance.
    pub fn collect_type_params(&self, out: &mut Vec<String>) {
        match self {
            Self::Named(name) if is_type_param_name(name) && !out.contains(name) => out.push(name.clone()),
            Self::Named(_) => {}
            Self::Generic { args, .. } => args.iter().for_each(|arg| arg.collect_type_params(out)),
            Self::Array { elem, .. } => elem.collect_type_params(out),
            Self::IntLit(_) => {}
            Self::Binary { lhs, rhs, .. } => {
                lhs.collect_type_params(out);
                rhs.collect_type_params(out);
            }
            Self::Group(inner) => inner.collect_type_params(out),
            Self::Fn { params, ret, .. } => {
                params.iter().for_each(|p| p.ty.collect_type_params(out));
                ret.collect_type_params(out);
            }
        }
    }

    /// True if any lowercase type parameter occurs in this type.
    #[must_use]
    pub fn has_type_param(&self) -> bool {
        let mut found = Vec::new();
        self.collect_type_params(&mut found);
        !found.is_empty()
    }
}

/// True for an identifier starting with a lowercase ASCII letter.
#[must_use]
pub fn is_lowercase_ident(s: &str) -> bool {
    s.chars().next().is_some_and(|c| c.is_ascii_lowercase())
}

/// True for the spelling of an opaque type parameter: a lowercase name that is not a
/// namespace path (`bank::Account` names a declaration).
#[must_use]
pub fn is_type_param_name(s: &str) -> bool {
    is_lowercase_ident(s) && !s.contains("::")
}

/// The identifier portion of a generic parameter entry (`"n: Int"` -> `"n"`, `"t"` -> `"t"`).
#[must_use]
pub fn type_param_name(param: &str) -> &str {
    param.split(':').next().unwrap_or(param).trim()
}

impl fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Named(n) => write!(f, "{n}"),
            Self::Generic { name, args } => {
                write!(f, "{name}<")?;
                for (i, a) in args.iter().enumerate() {
                    if i != 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{a}")?;
                }
                write!(f, ">")
            }
            Self::Array { elem, size } => write!(f, "Array<{elem}, {size}>"),
            Self::IntLit(n) => write!(f, "{n}"),
            Self::Binary { op: TypeBinOp::Pow, lhs, rhs } => write!(f, "{lhs}^{rhs}"),
            Self::Binary { op, lhs, rhs } => write!(f, "{lhs} {op} {rhs}"),
            Self::Group(inner) => write!(f, "({inner})"),
            Self::Fn { params, ret, effects, once, contracts } => {
                write!(f, "{}(", if *once { "FnOnce" } else { "Fn" })?;
                for (i, p) in params.iter().enumerate() {
                    if i != 0 {
                        write!(f, ", ")?;
                    }
                    if p.mode != ParamMode::Read {
                        write!(f, "{} ", p.mode)?;
                    }
                    if let Some(name) = &p.name {
                        write!(f, "{name}: ")?;
                    }
                    write!(f, "{}", p.ty)?;
                }
                write!(f, ") returns {ret}")?;
                if !effects.is_pure() {
                    write!(f, " effects {effects}")?;
                }
                for clause in &contracts.0 {
                    match clause {
                        ContractClause::Requires(e, _) => write!(f, " requires {}", crate::parser::format_expr(e))?,
                        ContractClause::Ensures(e, _) => write!(f, " ensures {}", crate::parser::format_expr(e))?,
                        ContractClause::Decreases(e, _) => write!(f, " decreases {}", crate::parser::format_expr(e))?,
                    }
                }
                Ok(())
            }
        }
    }
}

/// One parameter slot of a function type: passing mode, optional name, and type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct FnParamType {
    pub mode: ParamMode,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    pub ty: TypeExpr,
}

/// Contract clauses (`requires` / `ensures`) attached to a `Fn` type.
/// Thin wrapper so [`TypeExpr`] preserves `Eq` and `Ord` for `BTreeSet<TypeExpr>`.
#[derive(Debug, Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(transparent)]
pub struct FnTypeContracts(pub Vec<ContractClause>);

impl FnTypeContracts {
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl Eq for FnTypeContracts {}

impl PartialOrd for FnTypeContracts {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for FnTypeContracts {
    fn cmp(&self, other: &Self) -> Ordering {
        if self.0.is_empty() && other.0.is_empty() {
            return Ordering::Equal;
        }
        format!("{:?}", self.0).cmp(&format!("{:?}", other.0))
    }
}

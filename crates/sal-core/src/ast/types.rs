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

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub mode: ParamMode,
    pub name: String,
    pub ty: TypeExpr,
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

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub enum TypeExpr {
    Named(String),
    Generic { name: String, args: Vec<TypeExpr> },
    Array { elem: Box<TypeExpr>, size: usize },
    /// Checked closure / function-value type: `Fn(Int, edit Bool) returns String`.
    Fn {
        params: Vec<FnParamType>,
        ret: Box<TypeExpr>,
        /// Boxed so `TypeExpr` stays 48 bytes (deep parser recursion is stack-bound).
        effects: Box<EffectSet>,
        /// True for a single-use linear closure (captures a `must` value by `take`).
        #[serde(default)]
        once: bool,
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
            Self::Fn { params, ret, effects, once } => Self::Fn {
                params: params.iter().map(|p| FnParamType { mode: p.mode, ty: p.ty.substitute(subst) }).collect(),
                ret: Box::new(ret.substitute(subst)),
                effects: effects.clone(),
                once: *once,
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
            Self::Fn { params, ret, effects, once } => {
                write!(f, "{}(", if *once { "FnOnce" } else { "Fn" })?;
                for (i, p) in params.iter().enumerate() {
                    if i != 0 {
                        write!(f, ", ")?;
                    }
                    if p.mode != ParamMode::Read {
                        write!(f, "{} ", p.mode)?;
                    }
                    write!(f, "{}", p.ty)?;
                }
                write!(f, ") returns {ret}")?;
                if !effects.is_pure() {
                    write!(f, " effects {effects}")?;
                }
                Ok(())
            }
        }
    }
}

/// One parameter slot of a function type: its passing mode and type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
pub struct FnParamType {
    pub mode: ParamMode,
    pub ty: TypeExpr,
}

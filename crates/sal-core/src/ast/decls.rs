use super::{Expr, Span, Stmt, TypeExpr, Visibility};
use serde::{Deserialize, Serialize};
use std::fmt;

/// Target-specific body override (`target(wasm) ...`) checked against the enclosing
/// function's shared signature, effects, and contracts.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetOverride {
    pub target: crate::targets::TargetId,
    pub body: Vec<Stmt>,
    pub span: Span,
}

/// `[public|private] const name [: Type] = expr`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct ConstDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub ty: Option<TypeExpr>,
    pub value: Expr,
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

/// `[public|private] (global|thread_local) var name: Type = expr`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GlobalDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub is_thread_local: bool,
    pub ty: TypeExpr,
    pub value: Expr,
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

/// GPU shader entry-point stage modifier on a function declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum GpuStage {
    /// `gpu compute(workgroup = (x, y, z))`
    Compute { workgroup: [u32; 3] },
    /// `gpu vertex`
    Vertex,
    /// `gpu fragment`
    Fragment,
}

impl fmt::Display for GpuStage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Compute { workgroup: [x, y, z] } => {
                write!(f, "gpu compute(workgroup = ({x}, {y}, {z}))")
            }
            Self::Vertex => f.write_str("gpu vertex"),
            Self::Fragment => f.write_str("gpu fragment"),
        }
    }
}

/// One member of a `flags Name [: BackingType] ... end` declaration.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FlagMember {
    pub name: String,
    pub value: Expr,
    pub span: Span,
}

/// `[private] flags Name [: BackingType] (member = expr)* end`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FlagsDecl {
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub backing: Option<TypeExpr>,
    pub members: Vec<FlagMember>,
    #[serde(default)]
    pub namespace: Vec<String>,
    #[serde(default)]
    pub visibility: Visibility,
    pub span: Span,
}

/// One item inside a `guarantees ...` clause on a function declaration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum GuaranteeKind {
    AllocZero,
    RcZero,
    LocksZero,
    NoRecursion,
    StaticScratch(u128),
    Deterministic,
    Branchless,
}

impl fmt::Display for GuaranteeKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::AllocZero => f.write_str("alloc = 0"),
            Self::RcZero => f.write_str("rc = 0"),
            Self::LocksZero => f.write_str("locks = 0"),
            Self::NoRecursion => f.write_str("no_recursion"),
            Self::StaticScratch(n) => write!(f, "static_scratch <= {n}"),
            Self::Deterministic => f.write_str("deterministic"),
            Self::Branchless => f.write_str("branchless"),
        }
    }
}

/// One guarantee item with its source span.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuaranteeItem {
    pub kind: GuaranteeKind,
    pub span: Span,
}

/// A `guarantees item1, item2, ...` clause on a function declaration.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GuaranteeClause {
    pub items: Vec<GuaranteeItem>,
    pub span: Span,
}

impl fmt::Display for GuaranteeClause {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("guarantees ")?;
        for (i, item) in self.items.iter().enumerate() {
            if i > 0 {
                f.write_str(", ")?;
            }
            write!(f, "{}", item.kind)?;
        }
        Ok(())
    }
}

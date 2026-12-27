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

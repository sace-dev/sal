use super::{Expr, Span, Stmt, TypeExpr, Visibility};
use serde::{Deserialize, Serialize};

/// Target-specific body override (`target(wasm) ...`) checked against the enclosing
/// function's shared signature, effects, and contracts.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct TargetOverride {
    pub target: crate::targets::TargetId,
    pub body: Vec<Stmt>,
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

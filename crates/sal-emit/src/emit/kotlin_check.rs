//! Kotlin lowering-error refinement: names `try (?)` / method calls when `SAL-MIR` lowering
//! rejected them. All capability, heap, builtin, `edit`, aliasing, and view checks live in the
//! shared `mir_gate` / `common` / `p112_views` modules.

#![forbid(unsafe_code)]

use super::TARGET;
use crate::emit::p111_walk::Node as AstNode;
use crate::emit::p112::walk_fn;
use crate::emit::{EmitError, unsupported};
use sal_core::ast::{Expr, Item, Module};

/// Replaces a lowering error about `?` / method calls with the source construct it rejected.
// @sace-calls walk_fn
pub fn explain(module: &Module, err: EmitError) -> EmitError {
    let EmitError::Unsupported { construct, .. } = &err;
    if !construct.contains("`?`") {
        return err;
    }
    let mut found: Option<String> = None;
    for item in &module.items {
        if let Item::Fn(f) = item {
            walk_fn(f, &mut |node| {
                found = found.take().or_else(|| match node {
                    AstNode::Expr(Expr::Try { .. }) => Some("try (?)".to_string()),
                    AstNode::Expr(Expr::MethodCall { method, .. }) => Some(format!("method call `.{method}(...)`")),
                    _ => None,
                });
            });
        }
    }
    found.map_or(err, |c| unsupported(TARGET, c))
}

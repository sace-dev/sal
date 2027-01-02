//! Container-scoped `Item::Use` & UFCS method dependency helpers for `sal-sace` validation.

use sace_model::{ContainerId, Diagnostic, Snapshot, SymbolId};
use sal_core::ast::{AstChild, Expr, Stmt};
use sal_core::{Item, UseDecl, expand_item_uses, parse_item};
use std::collections::{BTreeMap, BTreeSet};

/// All live `Item::Use` declarations in `container_id`, in member order.
pub(super) fn container_uses_for(
    snapshot: &Snapshot,
    container_id: &ContainerId,
    language: &str,
) -> Vec<UseDecl> {
    let Some(ctr) = snapshot.containers.get(container_id) else {
        return Vec::new();
    };
    let mut uses = Vec::new();
    for sym_id in &ctr.members {
        if let Some(sv) = snapshot.symbols.get(sym_id)
            && sv.alive
            && sv.language == language
            && sv.kind == "use"
            && let Ok(Item::Use(u)) = parse_item(&sv.body)
        {
            uses.push(u);
        }
    }
    uses
}

fn collect_expr_methods(expr: &Expr, out: &mut BTreeSet<String>) {
    if let Expr::MethodCall { method, .. } = expr {
        out.insert(method.clone());
    }
    expr.visit_children(|child| match child {
        AstChild::Expr(e) => collect_expr_methods(e, out),
        AstChild::Block(stmts) => collect_block_methods(stmts, out),
    });
}

// @sace-calls collect_expr_methods
fn collect_block_methods(stmts: &[Stmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        stmt.visit_children(|child| match child {
            AstChild::Expr(e) => collect_expr_methods(e, out),
            AstChild::Block(block) => collect_block_methods(block, out),
        });
    }
}

/// Adds UFCS method candidate names (`ns::method`) for every namespace referenced or imported here.
// @sace-calls collect_block_methods
pub(super) fn collect_method_deps(
    item: &Item,
    container_uses: &[UseDecl],
    names: &mut BTreeSet<String>,
) {
    let mut methods = BTreeSet::new();
    match item {
        Item::Fn(f) => collect_block_methods(&f.body, &mut methods),
        Item::Test(t) => collect_block_methods(&t.body, &mut methods),
        _ => {}
    }
    if methods.is_empty() {
        return;
    }
    let mut prefixes: BTreeSet<String> = container_uses.iter().map(|u| u.path.join("::")).collect();
    if !item.namespace_path().is_empty() {
        prefixes.insert(item.namespace_path().join("::"));
    }
    let existing: Vec<String> = names.iter().cloned().collect();
    for name in &existing {
        if let Some((ns, _)) = name.rsplit_once("::") {
            prefixes.insert(ns.to_string());
        }
    }
    for method in &methods {
        names.insert(method.clone());
        for ns in &prefixes {
            names.insert(format!("{ns}::{method}"));
        }
    }
}

/// Expands every non-`Use` item in `context_items` against its own container's `Item::Use` list.
// @sace-calls container_uses_for
// @sace-calls expand_item_uses
pub(super) fn expand_context_uses(
    overlay_snapshot: &Snapshot,
    context_items: &BTreeMap<SymbolId, Item>,
    target_ids: &BTreeSet<SymbolId>,
    language: &str,
    diags: &mut Vec<Diagnostic>,
) -> BTreeMap<SymbolId, Item> {
    let context_refs: Vec<&Item> = context_items.values().collect();
    let mut uses_cache: BTreeMap<ContainerId, Vec<UseDecl>> = BTreeMap::new();
    let mut expanded = BTreeMap::new();
    for (sym_id, item) in context_items {
        if matches!(item, Item::Use(_)) {
            continue;
        }
        let Some(sv) = overlay_snapshot.symbols.get(sym_id) else {
            expanded.insert(sym_id.clone(), item.clone());
            continue;
        };
        let uses = uses_cache
            .entry(sv.container_id.clone())
            .or_insert_with(|| container_uses_for(overlay_snapshot, &sv.container_id, language));
        match expand_item_uses(item, uses, &context_refs) {
            Ok(out) => {
                expanded.insert(sym_id.clone(), out);
            }
            Err(err) => {
                if target_ids.contains(sym_id) {
                    for d in err.diagnostics {
                        diags.push(Diagnostic {
                            symbol_id: sym_id.clone(),
                            line: d.line,
                            message: d.message,
                            suggestion: d.suggestion,
                        });
                    }
                }
                expanded.insert(sym_id.clone(), item.clone());
            }
        }
    }
    expanded
}

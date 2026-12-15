//! `old(...)` discovery inside `ensures` clauses for `SAL-MIR` contract lowering (entry snapshot
//! `Let`s), plus the scan for parameters `ensures` reads directly. Each `old(e)` node is identified by its address
//! inside the function's `contracts`, so repeated textual `old(x)` occurrences stay distinct
//! and every snapshot is taken exactly once, in deterministic source order.

use sal_core::ast::{AstChild, ContractClause, Expr, Stmt};

/// Stable identity key for an [`Expr::Old`] AST node within `&FnDecl.contracts`.
#[must_use]
pub(crate) fn old_expr_key(expr: &Expr) -> usize {
    std::ptr::from_ref(expr).addr()
}

/// One pending node of the `old(...)` collection walk.
enum OldWalk<'e> {
    Expr(&'e Expr),
    Stmt(&'e Stmt),
}

/// Pushes the children of `stmt` so they pop in left-to-right source order.
fn push_stmt_children<'e>(stmt: &'e Stmt, stack: &mut Vec<OldWalk<'e>>) {
    let mut children = Vec::new();
    stmt.visit_children(|child| match child {
        AstChild::Expr(e) => children.push(OldWalk::Expr(e)),
        AstChild::Block(stmts) => children.extend(stmts.iter().map(OldWalk::Stmt)),
    });
    stack.extend(children.into_iter().rev());
}

/// Pushes the children of `expr` so they pop in left-to-right source order.
fn push_expr_children<'e>(expr: &'e Expr, stack: &mut Vec<OldWalk<'e>>) {
    let mut children = Vec::new();
    expr.visit_children(|child| match child {
        AstChild::Expr(e) => children.push(OldWalk::Expr(e)),
        AstChild::Block(stmts) => children.extend(stmts.iter().map(OldWalk::Stmt)),
    });
    stack.extend(children.into_iter().rev());
}

// @sace-calls stmt
/// Collects every outermost `Expr::Old` node inside `ContractClause::Ensures` clauses
/// (including those inside `if` / `match` branch bodies) in deterministic declaration and
/// left-to-right pre-order.
// @sace-calls push_expr_children
// @sace-calls push_stmt_children
#[must_use]
pub(crate) fn collect_old_exprs(contracts: &[ContractClause]) -> Vec<(usize, &Expr)> {
    let mut out = Vec::new();
    let mut stack: Vec<OldWalk<'_>> = Vec::new();
    for clause in contracts {
        let ContractClause::Ensures(root, _) = clause else {
            continue;
        };
        stack.push(OldWalk::Expr(root));
        while let Some(node) = stack.pop() {
            match node {
                OldWalk::Expr(expr @ Expr::Old { expr: inner, .. }) => out.push((old_expr_key(expr), inner.as_ref())),
                OldWalk::Expr(expr) => push_expr_children(expr, &mut stack),
                OldWalk::Stmt(stmt) => push_stmt_children(stmt, &mut stack),
            }
        }
    }
    out
}

// @sace-calls push_expr_children
// @sace-calls push_stmt_children
/// `true` if an `ensures` clause reads variable `name` outside every `old(...)` (reads inside
/// `old` use the entry snapshot instead).
#[must_use]
pub(crate) fn ensures_reads_outside_old(contracts: &[ContractClause], name: &str) -> bool {
    let roots = contracts.iter().filter_map(|c| if let ContractClause::Ensures(root, _) = c { Some(OldWalk::Expr(root)) } else { None });
    let mut stack: Vec<OldWalk<'_>> = roots.collect();
    while let Some(node) = stack.pop() {
        match node {
            OldWalk::Expr(Expr::Var(n, _)) if n == name => return true,
            OldWalk::Expr(Expr::Old { .. }) => {}
            OldWalk::Expr(expr) => push_expr_children(expr, &mut stack),
            OldWalk::Stmt(stmt) => push_stmt_children(stmt, &mut stack),
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::collect_old_exprs;
    use sal_core::ast::{Expr, Item};
    use sal_core::parse_module;

    // @sace-calls collect_old_exprs
    #[test]
    fn old_exprs_are_collected_once_each_in_source_order() -> Result<(), String> {
        let src = "function f(edit a: Int, edit b: Int) returns Int\n  effects none\n  ensures a == old(a) + 1 and b == old(b) + old(a)\ndo\n  a = a + 1\n  return 0\nend\n";
        let module = parse_module(src).map_err(|e| e.to_string())?;
        let Some(Item::Fn(f)) = module.items.first() else { return Err("expected one function".to_string()) };
        let names: Vec<String> = collect_old_exprs(&f.contracts)
            .into_iter()
            .map(|(_, e)| match e {
                Expr::Var(n, _) => n.clone(),
                other => format!("{other:?}"),
            })
            .collect();
        assert_eq!(names, ["a", "b", "a"]);
        let keys: std::collections::BTreeSet<usize> = collect_old_exprs(&f.contracts).into_iter().map(|(k, _)| k).collect();
        assert_eq!(keys.len(), 3, "every textual `old(...)` keeps its own snapshot key");
        Ok(())
    }
}

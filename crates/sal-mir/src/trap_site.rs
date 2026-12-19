//! Diagnostic trap sites (SAL audit #10): where in SAL source a runtime trap fired and what
//! failed there (the contract clause, expression, field, cast or index).
//!
//! Purely diagnostic. A [`FnTrapSites`] index is built from the `-g` statement spans of
//! [`crate::debug_map`] for exactly the `SAL-MIR` a backend lowers; it never changes that
//! module, so FIR hashes, proof-cache keys and every AOT / LLVM object stay byte-identical. A
//! backend locates a trap check by the addresses of the statement and the innermost expression
//! it is lowering when it emits the check (the same node identity `--proofs` sites use).

use crate::debug_map::{DebugSources, MirDebugMap, for_each_stmt};
use crate::mir::refs::{expr_children, stmt_parts};
use crate::mir::{MirExpr, MirExprKind, MirFunction, MirStmt, TRAP_ASSERT, TRAP_CONTRACT};
use sal_core::ast::{ContractClause, Item, Module, Span, UnaryOp};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

mod render;

pub use render::render_expr;
use render::{clip, place_text};

/// File name [`DebugSources::locate`] reports for a span outside every known file.
const UNKNOWN_FILE: &str = "<module>";

/// Source location and failing construct of one trap check.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct TrapSiteInfo {
    /// `SAL-MIR` function holding the check.
    pub function: String,
    /// Source file of the function (empty or `<module>` when unknown).
    pub file: String,
    /// 1-based source line and column of the statement or contract clause.
    pub line: u32,
    pub col: u32,
    /// The failing clause (`requires x >= 0`), expression (`a + b`), field, cast or index
    /// (empty when unknown).
    pub detail: String,
}

impl TrapSiteInfo {
    /// ``<fault> at line L:C in `f` (`detail`)``, or `at file:L:C` when the file is known.
    #[must_use]
    pub fn describe(&self, fault: &str) -> String {
        let mut out = if self.file.is_empty() || self.file == UNKNOWN_FILE {
            format!("{fault} at line {}:{} in `{}`", self.line, self.col, self.function)
        } else {
            format!("{fault} at {}:{}:{} in `{}`", self.file, self.line, self.col, self.function)
        };
        if !self.detail.is_empty() {
            let _ = write!(out, " (`{}`)", self.detail);
        }
        out
    }
}

/// Located spans of every `requires` clause of a module (they label `TRAP_CONTRACT` checks).
#[derive(Debug, Clone, Default)]
pub struct RequiresSpans(BTreeSet<(String, u32, u32)>);

impl RequiresSpans {
    // @sace-calls locate
    /// The `requires` clause spans of every function of `module`, located like the debug map.
    #[must_use]
    pub fn collect(module: &Module, sources: &DebugSources) -> Self {
        let mut spans = BTreeSet::new();
        for item in &module.items {
            let Item::Fn(f) = item else { continue };
            for clause in &f.contracts {
                if let ContractClause::Requires(_, at) = clause {
                    let (file, s) = sources.locate(*at);
                    spans.insert((file.to_string(), s.line, s.col));
                }
            }
        }
        Self(spans)
    }

    fn contains(&self, file: &str, span: Span) -> bool {
        self.0.contains(&(file.to_string(), span.line, span.col))
    }
}

/// Address identity of a `SAL-MIR` node.
fn addr<T>(node: &T) -> usize {
    std::ptr::from_ref(node).addr()
}

/// Spans and contract labels of one function's statements, by statement address.
#[derive(Debug, Default)]
pub struct FnTrapSites<'a> {
    function: String,
    file: String,
    stmts: BTreeMap<usize, (Span, &'a MirStmt)>,
    contracts: BTreeMap<usize, String>,
}

impl<'a> FnTrapSites<'a> {
    // @sace-calls for_each_stmt
    // @sace-calls label_block
    /// Index the statements of `f` that `map` (numbered on exactly `f`) gives a span.
    #[must_use]
    pub fn new(f: &'a MirFunction, map: &MirDebugMap, requires: &RequiresSpans) -> Self {
        let range = (f.name.clone(), 0)..=(f.name.clone(), u32::MAX);
        let numbered: BTreeMap<u32, Span> = map.stmt_spans.range(range).map(|((_, idx), span)| (*idx, *span)).collect();
        let file = map.fn_spans.get(&f.name).map(|(file, _)| file.clone()).unwrap_or_default();
        let mut stmts = BTreeMap::new();
        for_each_stmt(&f.body, &mut |idx, stmt| {
            if let Some(span) = numbered.get(&idx) {
                stmts.insert(addr(stmt), (*span, stmt));
            }
        });
        let mut sites = Self { function: f.name.clone(), file, stmts, contracts: BTreeMap::new() };
        sites.label_block(&f.body, requires);
        sites
    }

    /// `true` when statement `stmt` has a source span.
    #[must_use]
    pub fn knows(&self, stmt: &MirStmt) -> bool {
        self.stmts.contains_key(&addr(stmt))
    }

    // @sace-calls stmt_detail
    // @sace-calls clip
    /// The site of a `code` trap check emitted while lowering the statement at address `stmt`
    /// and, inside it, the expression at address `expr` (`0`: none); `None` without a span.
    #[must_use]
    pub fn site(&self, code: u8, stmt: usize, expr: usize) -> Option<TrapSiteInfo> {
        let &(span, s) = self.stmts.get(&stmt)?;
        let detail = match self.contracts.get(&stmt) {
            Some(label) if code == TRAP_CONTRACT => label.clone(),
            _ => stmt_detail(s, expr),
        };
        Some(TrapSiteInfo { function: self.function.clone(), file: self.file.clone(), line: span.line, col: span.col, detail: clip(detail) })
    }

    // @sace-calls contract_label
    // @sace-calls stmt_parts
    fn label_block(&mut self, block: &'a [MirStmt], requires: &RequiresSpans) {
        let mut prev = None;
        for stmt in block {
            if let MirStmt::TrapIf { cond, code: TRAP_CONTRACT } = stmt
                && let Some(label) = self.contract_label(stmt, cond, prev, requires)
            {
                self.contracts.insert(addr(stmt), label);
            }
            for nested in stmt_parts(stmt).1 {
                self.label_block(nested, requires);
            }
            prev = Some(stmt);
        }
    }

    // @sace-calls render_expr
    // @sace-calls negated
    // @sace-calls mentions_local
    // @sace-calls contains
    /// `requires <cond>` at a `requires` clause span, `invariant <e>` / `decreases <e>` after
    /// a loop clause's `$spec.*` snapshot, else `ensures <cond>`.
    fn contract_label(&self, stmt: &MirStmt, cond: &MirExpr, prev: Option<&MirStmt>, requires: &RequiresSpans) -> Option<String> {
        let &(span, _) = self.stmts.get(&addr(stmt))?;
        if requires.contains(&self.file, span) {
            return Some(format!("requires {}", render_expr(negated(cond))));
        }
        if let Some(MirStmt::Let { name, value, .. }) = prev
            && let Some(kind) = name.strip_prefix("$spec.")
            && mentions_local(cond, name)
        {
            let kind = kind.split('.').next().unwrap_or(kind);
            return Some(format!("{kind} {}", render_expr(value)));
        }
        Some(format!("ensures {}", render_expr(negated(cond))))
    }
}

/// `e` without one leading `not`.
fn negated(e: &MirExpr) -> &MirExpr {
    match &e.kind {
        MirExprKind::Unary { op: UnaryOp::Not, operand } => operand,
        _ => e,
    }
}

// @sace-calls expr_children
/// `true` when `e` reads local `name`.
fn mentions_local(e: &MirExpr, name: &str) -> bool {
    matches!(&e.kind, MirExprKind::Local(n) if n == name) || expr_children(e).into_iter().any(|c| mentions_local(c, name))
}

// @sace-calls expr_children
/// The sub-expression of `e` (or `e` itself) at address `target`.
fn find_expr(e: &MirExpr, target: usize) -> Option<&MirExpr> {
    if addr(e) == target {
        return Some(e);
    }
    expr_children(e).into_iter().find_map(|c| find_expr(c, target))
}

// @sace-calls stmt_parts
// @sace-calls find_expr
// @sace-calls render_expr
// @sace-calls place_text
/// Detail of a trap in `stmt`: the expression at `expr` when it belongs to `stmt`, else the
/// failing `assert` / `arraySet` / check condition.
fn stmt_detail(stmt: &MirStmt, expr: usize) -> String {
    if expr != 0
        && let Some(e) = stmt_parts(stmt).0.into_iter().find_map(|e| find_expr(e, expr))
    {
        return render_expr(e);
    }
    match stmt {
        MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Unary { op: UnaryOp::Not, operand }, .. }, code: TRAP_ASSERT } => format!("assert {}", render_expr(operand)),
        MirStmt::TrapIf { cond, .. } => render_expr(cond),
        MirStmt::ArraySet { place, index, value } => format!("arraySet({}, {}, {})", place_text(place), render_expr(index), render_expr(value)),
        _ => String::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::render::{clip, local_text};
    use super::{FnTrapSites, RequiresSpans, TrapSiteInfo, render_expr};
    use crate::debug_map::{DebugSources, lower_module_to_mir_debug};
    use crate::mir::{MirExpr, MirExprKind, MirStmt, MirType, TRAP_CONTRACT};
    use sal_core::ast::BinOp;
    use sal_core::numeric::IntWidth;

    #[test]
    fn describe_falls_back_to_the_bare_line_and_omits_an_empty_detail() {
        let mut site = TrapSiteInfo { function: "f".into(), file: "<module>".into(), line: 4, col: 3, detail: "a + b".into() };
        assert_eq!(site.describe("overflow"), "overflow at line 4:3 in `f` (`a + b`)");
        site.file = "v.sal".into();
        site.detail.clear();
        assert_eq!(site.describe("overflow"), "overflow at v.sal:4:3 in `f`");
        assert_eq!(local_text("x.2"), "x");
        assert_eq!(local_text("old.1"), "old(…)");
        assert_eq!(clip("x".repeat(200)).chars().count(), 96);
        let int = |n| MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Int(n));
        let bin = |op, l, r| MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Binary { op, lhs: Box::new(l), rhs: Box::new(r) });
        let e = bin(BinOp::Sub, bin(BinOp::Sub, int(1), int(2)), bin(BinOp::Mul, int(3), bin(BinOp::Add, int(4), int(5))));
        assert_eq!(render_expr(&e), "1 - 2 - 3 * (4 + 5)");
        assert_eq!(render_expr(&bin(BinOp::Sub, int(1), bin(BinOp::Sub, int(2), int(3)))), "1 - (2 - 3)");
    }

    // @sace-calls render_expr
    #[test]
    fn requires_and_ensures_checks_are_labelled_with_their_clause() -> Result<(), String> {
        let src = "function f(x: Int) returns Int\n  requires x >= 0\n  ensures result > x\ndo\n  return x\nend\n";
        let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        let sources = DebugSources::default();
        let (mir, map) = lower_module_to_mir_debug(&module, None, &sources).map_err(|e| e.to_string())?;
        let f = mir.functions.iter().find(|f| f.name == "f").ok_or("no f")?;
        let sites = FnTrapSites::new(f, &map, &RequiresSpans::collect(&module, &sources));
        let mut labels = Vec::new();
        crate::debug_map::for_each_stmt(&f.body, &mut |_, stmt| {
            if let MirStmt::TrapIf { code: TRAP_CONTRACT, cond } = stmt {
                let site = sites.site(TRAP_CONTRACT, std::ptr::from_ref(stmt).addr(), 0);
                labels.push((site.map(|s| (s.line, s.col, s.detail)), render_expr(cond)));
            }
        });
        assert_eq!(labels.first().and_then(|l| l.0.clone()), Some((2, 3, "requires x >= 0".to_string())), "{labels:?}");
        assert!(labels.get(1).and_then(|l| l.0.as_ref()).is_some_and(|s| s.0 == 5 && s.2 == "ensures result > x"), "{labels:?}");
        Ok(())
    }
}

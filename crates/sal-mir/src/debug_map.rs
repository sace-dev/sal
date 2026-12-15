//! `-g` source side table for `SAL-MIR` (SAL 1.1.4, Track D2).
//!
//! `Span` carries no file name and `MirStmt` carries no span, so `sal build -g` keeps both on the
//! side. [`DebugSources`] maps a span of the joined multi-file projection back to its file, and
//! [`lower_module_to_mir_debug`] returns the module [`lower_module_to_mir`](crate::mir::lower_module_to_mir) builds plus a
//! [`MirDebugMap`] from each function, and from each statement (by its pre-order index, see
//! [`for_each_stmt`]), to a source span.
//!
//! The one lowering records the spans itself: with `-g`, before the `SAL-MIR` of every source
//! statement (including those of `if` / `match` expression bodies, of lifted closures and each
//! `requires` clause) it puts an inert *span marker*, an `Int64` expression statement whose
//! value no literal can spell, and strips every marker again once the function is lowered. Each
//! remaining statement takes the span of the last marker before it in its block (else that of
//! its enclosing statement): what lowering made for a source statement is located at it.
//! A marker only ever precedes what lowering makes for its statement (one before which nothing
//! was made is dropped again), so it never ends a block that would end without it: no lowering
//! decision, which reads a block's last statement, sees one.
//!
//! A later pass that inserts, drops or moves statements (`scrub_temps`, `optimize_mir`, the
//! native ownership and scope-release step) carries the spans with [`carry_spans`]: the pass runs
//! on the plain module, whose result is exactly what is emitted, and on a copy with a marker
//! wherever the span changes; when the copy, stripped, equals the plain result, every statement
//! takes the span of the statement it was made for (an inserted release takes the span of the
//! `return` or block end it serves). A pass that a marker would change only drops
//! that function's statement spans, never the code.

use crate::mir::{MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use sal_core::ast::{Module, Span};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// The first line of every source file in the joined projection, mapped to that file's path.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct DebugSources {
    pub starts: BTreeMap<u32, String>,
}

impl DebugSources {
    /// The file holding joined line `span.line`, and `span` relative to that file.
    #[must_use]
    pub fn locate(&self, span: Span) -> (&str, Span) {
        self.starts.range(..=span.line).next_back().map_or(("<module>", span), |(&start, file)| {
            (file.as_str(), Span::new(span.line - start + 1, span.col))
        })
    }
}

/// Source spans of one lowered module (lines are local to each function's file).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct MirDebugMap {
    /// `SAL-MIR` function name -> (source file, span of its declaration).
    pub fn_spans: BTreeMap<String, (String, Span)>,
    /// (`SAL-MIR` function name, statement pre-order index) -> span of its source statement.
    pub stmt_spans: BTreeMap<(String, u32), Span>,
}

/// Each function's statement spans, in [`for_each_stmt`] pre-order (`None`: no source span).
pub(crate) type FnSpans = BTreeMap<String, Vec<Option<Span>>>;

/// Value of span marker `0`: `Int64`-typed yet far outside `Int64`, so no literal spells one.
const SPAN_MARK: i128 = 1 << 100;

// @sace-calls walk_stmts
/// Visit every statement of `body` in source pre-order, numbered like `sites`: a statement, then
/// its `then` / `else`, loop and arm bodies, left to right.
pub fn for_each_stmt<'a>(body: &'a [MirStmt], visit: &mut impl FnMut(u32, &'a MirStmt)) {
    let mut next = 0;
    walk_stmts(body, &mut next, visit);
}

fn walk_stmts<'a>(body: &'a [MirStmt], next: &mut u32, visit: &mut impl FnMut(u32, &'a MirStmt)) {
    for stmt in body {
        visit(*next, stmt);
        *next += 1;
        match stmt {
            MirStmt::If { then_body, else_body, .. } => {
                walk_stmts(then_body, next, visit);
                walk_stmts(else_body, next, visit);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => walk_stmts(body, next, visit),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|arm| walk_stmts(&arm.body, next, visit)),
            _ => {}
        }
    }
}

/// Span marker `k`: an inert expression statement (see the module docs).
pub(crate) fn span_marker(k: usize) -> MirStmt {
    let k = i128::try_from(k).unwrap_or(0);
    MirStmt::Expr(MirExpr::new(MirType::Int(IntWidth::Int64), MirExprKind::Int(SPAN_MARK + k)))
}

/// The index `k` of span marker `stmt`.
fn marker_index(stmt: &MirStmt) -> Option<usize> {
    match stmt {
        MirStmt::Expr(MirExpr { ty: MirType::Int(IntWidth::Int64), kind: MirExprKind::Int(v) }) => usize::try_from(v.checked_sub(SPAN_MARK)?).ok(),
        _ => None,
    }
}

/// The nested statement blocks of `stmt`, in [`for_each_stmt`] pre-order.
fn blocks_mut(stmt: &mut MirStmt) -> Vec<&mut Vec<MirStmt>> {
    match stmt {
        MirStmt::If { then_body, else_body, .. } => vec![then_body, else_body],
        MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => vec![body],
        MirStmt::Match { arms, .. } => arms.iter_mut().map(|arm| &mut arm.body).collect(),
        _ => Vec::new(),
    }
}

// @sace-calls span_marker
// @sace-calls blocks_mut
// @sace-calls mark_body
/// `body` with span marker `k` before its statement of pre-order index `k` (`next` counts on)
/// whenever that statement's span `spans[k]` (else `outer`, its enclosing statement's) differs
/// from the one before it: [`strip_body`] inverts it, and statements one source statement made
/// stay adjacent (a `for` invariant's snapshot and its check, see [`crate::mir::for_head`]).
fn mark_body(body: Vec<MirStmt>, spans: &[Option<Span>], next: &mut usize, outer: Option<Span>) -> Vec<MirStmt> {
    let (mut out, mut cur) = (Vec::with_capacity(body.len()), outer);
    for mut stmt in body {
        let span = spans.get(*next).copied().flatten().or(outer);
        if span != cur {
            out.push(span_marker(*next));
            cur = span;
        }
        *next += 1;
        for block in blocks_mut(&mut stmt) {
            *block = mark_body(std::mem::take(block), spans, next, span);
        }
        out.push(stmt);
    }
    out
}

// @sace-calls marker_index
// @sace-calls blocks_mut
// @sace-calls strip_body
/// `body` without its span markers. `order` gets the span of every remaining statement in
/// pre-order: that of the last marker before it in its block (`marks[k]` for marker `k`), else
/// `outer`, the span of the enclosing statement.
fn strip_body(body: Vec<MirStmt>, outer: Option<Span>, marks: &[Option<Span>], order: &mut Vec<Option<Span>>) -> Vec<MirStmt> {
    let (mut out, mut cur) = (Vec::with_capacity(body.len()), outer);
    for mut stmt in body {
        if let Some(k) = marker_index(&stmt) {
            cur = marks.get(k).copied().flatten().or(outer);
            continue;
        }
        order.push(cur);
        for block in blocks_mut(&mut stmt) {
            *block = strip_body(std::mem::take(block), cur, marks, order);
        }
        out.push(stmt);
    }
    out
}

// @sace-calls mark_body
// @sace-calls strip_body
/// Run `pass` on `mir`, whose result is exactly what `pass` makes of it, and with `spans`
/// (numbered on `mir`) carry them across it (see the module docs). A function whose marked
/// copy does not strip back to its plain result loses its statement spans.
///
/// # Errors
/// Whatever `pass` returns for the plain module.
pub(crate) fn carry<R, E>(mir: &mut MirModule, spans: Option<&mut FnSpans>, mut pass: impl FnMut(&mut MirModule) -> Result<R, E>) -> Result<R, E> {
    let Some(spans) = spans else { return pass(mir) };
    let mut marked = mir.clone();
    for f in &mut marked.functions {
        let marks = spans.get(&f.name).map_or(&[][..], Vec::as_slice);
        f.body = mark_body(std::mem::take(&mut f.body), marks, &mut 0, None);
    }
    let out = pass(mir)?;
    let mut bodies: BTreeMap<String, Vec<MirStmt>> = BTreeMap::new();
    if pass(&mut marked).is_ok() {
        bodies.extend(marked.functions.into_iter().map(|f| (f.name, f.body)));
    }
    let mut next = FnSpans::new();
    for f in &mir.functions {
        let (Some(body), Some(marks)) = (bodies.remove(&f.name), spans.get(&f.name)) else { continue };
        let mut order = Vec::new();
        if strip_body(body, None, marks, &mut order) == f.body {
            next.insert(f.name.clone(), order);
        }
    }
    *spans = next;
    Ok(out)
}

// @sace-calls for_each_stmt
// @sace-calls carry
/// [`carry`] for the statement spans of `map`, numbered on `mir` (`sal build -g` runs the native
/// ownership and scope-release step through it).
///
/// # Errors
/// Whatever `pass` returns for the plain module.
pub fn carry_spans<R, E>(mir: &mut MirModule, map: &mut MirDebugMap, pass: impl FnMut(&mut MirModule) -> Result<R, E>) -> Result<R, E> {
    let mut spans = FnSpans::new();
    for f in &mir.functions {
        let numbered: BTreeMap<u32, Span> = map.stmt_spans.range((f.name.clone(), 0)..=(f.name.clone(), u32::MAX)).map(|((_, i), s)| (*i, *s)).collect();
        let mut order = Vec::new();
        for_each_stmt(&f.body, &mut |idx, _| order.push(numbered.get(&idx).copied()));
        spans.insert(f.name.clone(), order);
    }
    let out = carry(mir, Some(&mut spans), pass)?;
    map.stmt_spans = spans.into_iter().flat_map(|(name, order)| (0u32..).zip(order).filter_map(move |(idx, s)| Some(((name.clone(), idx), s?)))).collect();
    Ok(out)
}

/// Spans recorded by one lowering (see the module docs).
#[derive(Debug, Default)]
pub(crate) struct LoweredSpans {
    /// Declaration span of each lowered function (a lifted closure is declared at its literal).
    decls: BTreeMap<String, Span>,
    stmts: FnSpans,
}

impl LoweredSpans {
    /// The statement spans, for [`carry`].
    pub(crate) fn stmts_mut(&mut self) -> &mut FnSpans {
        &mut self.stmts
    }

    // @sace-calls strip_body
    /// Strip the span markers lowering put in `f` (`marks[k]` is the span of marker `k`), and
    /// record its declaration span `decl` and the span of each remaining statement.
    pub(crate) fn record(&mut self, f: &mut MirFunction, decl: Span, marks: &[Option<Span>]) {
        let mut order = Vec::new();
        f.body = strip_body(std::mem::take(&mut f.body), None, marks, &mut order);
        self.decls.insert(f.name.clone(), decl);
        self.stmts.insert(f.name.clone(), order);
    }
}

// @sace-calls lower_module_to_mir_spanned
// @sace-calls locate
/// [`lower_module_to_mir`] plus the source spans of its functions and statements. `sources`
/// maps the joined lines of `module` to files; a function without a declaration span (a
/// synthesized helper) takes that of its first located statement.
///
/// # Errors
/// Returns [`MirError`] if lowering fails.
///
/// [`lower_module_to_mir`]: crate::mir::lower_module_to_mir
pub fn lower_module_to_mir_debug(module: &Module, entries: Option<&[&str]>, sources: &DebugSources) -> Result<(MirModule, MirDebugMap), MirError> {
    let mut spans = LoweredSpans::default();
    let mir = crate::mir::lower_module_to_mir_spanned(module, entries, Some(&mut spans))?;
    let mut map = MirDebugMap::default();
    for f in &mir.functions {
        let order = spans.stmts.remove(&f.name).unwrap_or_default();
        let first = order.iter().flatten().next().copied();
        let Some(decl) = spans.decls.get(&f.name).copied().filter(|s| s.line > 0).or(first) else { continue };
        let (file, at) = sources.locate(decl);
        map.fn_spans.insert(f.name.clone(), (file.to_string(), at));
        for (idx, span) in (0u32..).zip(order) {
            if let Some(span) = span {
                map.stmt_spans.insert((f.name.clone(), idx), sources.locate(span).1);
            }
        }
    }
    Ok((mir, map))
}

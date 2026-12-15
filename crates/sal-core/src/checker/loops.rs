//! `for var in start..end` ranges and `break` / `continue` loop exits.

use super::bitwise::integer_width;
use super::match_stmt::check_block_local_must_leaks;
use super::{FnChecker, LocalBinding, ScopeState};
use crate::ast::{Expr, Span, Stmt, TypeExpr};
use std::collections::{BTreeMap, BTreeSet};

/// Upper bound on loop-body passes; origins only grow, over finitely many local variables.
const MAX_LOOP_PASSES: usize = 8;

/// One enclosing loop: the first binding id created inside it and the ids already
/// moved when it was entered.
#[derive(Debug, Clone)]
pub(crate) struct LoopFrame {
    pub(super) watermark: u64,
    entry_moved: BTreeSet<u64>,
    defer_depth: usize,
    /// Outer bindings moved on some path that leaves the loop by `break`.
    break_moved: BTreeSet<u64>,
    /// Outer bindings a nested loop already reported as moved on its back edge.
    reported: BTreeSet<u64>,
    /// Storage origins borrowed by a `for item in collection` loop while iterating.
    pub(super) iter_origins: Vec<(String, u64)>,
}

/// Enters a loop whose body bindings start at the next binding id.
pub(super) fn push_loop_frame(checker: &mut FnChecker<'_>) {
    push_loop_frame_with_origins(checker, Vec::new());
}

fn push_loop_frame_with_origins(checker: &mut FnChecker<'_>, iter_origins: Vec<(String, u64)>) {
    checker.loop_stack.push(LoopFrame {
        watermark: checker.next_binding_id,
        entry_moved: checker.moved_ids.clone(),
        defer_depth: checker.defer_frames.len(),
        break_moved: BTreeSet::new(),
        reported: BTreeSet::new(),
        iter_origins,
    });
}

/// Leaves the innermost loop (entered in state `before`; its last body pass `diverged` or
/// not). A non-linear binding from before the loop that the body moves (`take xs`) on a path
/// back to the loop head would be used again, after the move, by the next iteration (linear
/// `must` values are `reject_outer_must_moves`' job). Every binding moved on a path out of the
/// loop, back edge or `break`, stays moved after it.
// @sace-calls reject_outer_must_moves
pub(super) fn finish_loop(checker: &mut FnChecker<'_>, before: ScopeState, diverged: bool, keyword: &str, span: Span) {
    let frame = checker.loop_stack.pop();
    reject_outer_must_moves(checker, &before, keyword, span);
    let fresh = |id: &u64| !before.moved_ids.contains(id) && before.locals.values().any(|b| b.id == *id && !b.is_must);
    let back_edge: Vec<u64> = if diverged { Vec::new() } else { checker.moved_ids.iter().copied().filter(fresh).collect() };
    // A `while` condition's moves happen before the body is first entered.
    let exits = frame.as_ref().map(|f| f.break_moved.iter().chain(&f.entry_moved).copied().filter(fresh).collect());
    let mut moved: BTreeSet<u64> = exits.unwrap_or_default();
    for id in back_edge {
        moved.insert(id);
        if frame.as_ref().is_some_and(|f| f.reported.contains(&id)) {
            continue;
        }
        let Some(name) = before.locals.iter().find(|(_, b)| b.id == id).map(|(n, _)| n.clone()) else { continue };
        checker.push(
            span,
            format!("`{name}` is moved (`take`) inside a `{keyword}` loop but bound before it: the next iteration would use it after the move"),
            Some(format!("move `{name}` after the loop, bind a fresh value inside the loop, or `break` / `return` right after moving it")),
        );
        for f in &mut checker.loop_stack {
            f.reported.insert(id);
        }
    }
    checker.restore_scope_state(before);
    checker.moved_ids.extend(moved);
}

/// Origins of every view bound before the loop (binding ids below `watermark`).
fn outer_view_origins(checker: &FnChecker<'_>, watermark: u64) -> BTreeMap<u64, BTreeSet<(String, u64)>> {
    checker
        .slice_borrows
        .range(..watermark)
        .map(|(id, borrow)| (*id, borrow.origins.iter().cloned().collect()))
        .collect()
}

/// Checks a loop body (and a `while` condition) to a fixed point over slice borrows: a view
/// re-pointed inside the body (`s = asSlice(ys)`) still borrows `ys` when the next iteration
/// starts, so the body is re-checked from the loop-entry state until no view bound before
/// the loop gains an origin. Only the final pass's diagnostics are kept.
// @sace-calls outer_view_origins
// @sace-calls check_block_local_must_leaks
pub(super) fn check_loop_body(
    checker: &mut FnChecker<'_>,
    before: &ScopeState,
    cond: Option<&Expr>,
    body: &[Stmt],
    span: Span,
) -> bool {
    let (saved, next_id, diags) = (checker.scope_state(), checker.next_binding_id, checker.diags.len());
    for pass in 1..=MAX_LOOP_PASSES {
        let carried = outer_view_origins(checker, next_id);
        if pass > 1 && let Some(cond) = cond { let _ = checker.check_expr(cond); }
        checker.push_defer_frame();
        let diverged = checker.check_stmts(body);
        checker.pop_defer_frame(!diverged, span);
        if !diverged { check_block_local_must_leaks(checker, before, span); }
        if outer_view_origins(checker, next_id) == carried || pass == MAX_LOOP_PASSES {
            return diverged;
        }
        checker.diags.truncate(diags);
        checker.restore_scope_state(saved.clone());
        checker.next_binding_id = next_id;
    }
    false
}

/// Integer type shared by both range bounds; an untyped literal bound takes its sibling's type.
fn check_range_bounds(
    construct: &str,
    checker: &mut FnChecker<'_>,
    start: &Expr,
    end: &Expr,
    span: Span,
) -> Option<TypeExpr> {
    let (start_ty, end_ty) = if start.is_untyped_numeric() && !end.is_untyped_numeric() {
        let end_ty = checker.check_expr(end);
        (checker.check_expr_expected(start, end_ty.as_ref()), end_ty)
    } else {
        let start_ty = checker.check_expr(start);
        let end_ty = checker.check_expr_expected(end, start_ty.as_ref());
        (start_ty, end_ty)
    };
    let (start_ty, end_ty) = (start_ty?, end_ty?);
    if integer_width(&start_ty).is_none() || !checker.table.types_equal(&start_ty, &end_ty) {
        checker.push(
            span,
            format!(
                "`{construct}` range bounds must share one integer type (`Int`, `Int8`..`UInt64`), got `{start_ty}` and `{end_ty}`"
            ),
            None,
        );
        return None;
    }
    Some(start_ty)
}

/// Loops may not consume a linear `must` value bound outside the loop.
pub(super) fn reject_outer_must_moves(
    checker: &mut FnChecker<'_>,
    before: &ScopeState,
    keyword: &str,
    span: Span,
) {
    let consumed: Vec<String> = before
        .locals
        .iter()
        .filter(|(_, orig)| {
            orig.is_must
                && !before.moved_ids.contains(&orig.id)
                && checker.moved_ids.contains(&orig.id)
        })
        .map(|(name, _)| name.clone())
        .collect();
    for name in consumed {
        checker.push(
            span,
            format!("cannot consume outer linear `must` value `{name}` inside a `{keyword}` loop"),
            None,
        );
    }
}

pub(super) fn check_for_stmt(
    checker: &mut FnChecker<'_>,
    var: &str,
    start: &Expr,
    end: &Expr,
    body: &[Stmt],
    span: Span,
) {
    // @sace-calls check_range_bounds, reject_outer_must_moves
    let ty = check_range_bounds("for", checker, start, end, span).unwrap_or_else(|| TypeExpr::named("Int"));
    let before = checker.scope_state();
    if let Some(prev) = checker.locals.get(var)
        && prev.is_must
        && !checker.moved_ids.contains(&prev.id)
    {
        checker.push(
            span,
            format!("loop variable `{var}` cannot shadow unconsumed linear `must` value (bound at line {})", prev.span.line),
            None,
        );
    }
    let bounds_diverged = std::mem::take(&mut checker.diverged_expr);
    // @sace-calls push_loop_frame
    push_loop_frame(checker);
    let id = checker.next_binding_id;
    checker.next_binding_id += 1;
    // The loop variable lives in the body's block.
    let binding = LocalBinding { id, ty, mutable: false, is_must: false, span, scope: checker.depth + 1 };
    checker.locals.insert(var.to_string(), binding);
    // @sace-calls check_loop_body
    // @sace-calls finish_loop
    let diverged = check_loop_body(checker, &before, None, body, span);
    finish_loop(checker, before, diverged, "for", span);
    checker.diverged_expr = bounds_diverged;
}

/// Typechecks `for var in collection ... end` over `Array<T, N>`, `List<T>`, and `Slice<T>`.
// @sace-calls push_loop_frame_with_origins
// @sace-calls iter_borrow_origins
// @sace-calls note_handle_copy
// @sace-calls check_loop_body
// @sace-calls finish_loop
pub(super) fn check_for_each_stmt(
    checker: &mut FnChecker<'_>,
    var: &str,
    iter: &Expr,
    body: &[Stmt],
    span: Span,
) {
    let Some(iter_ty) = checker.check_expr(iter) else {
        return;
    };
    let (elem_ty, is_slice) = match &iter_ty {
        TypeExpr::Array { elem, .. } => ((**elem).clone(), false),
        TypeExpr::Generic { name, args } if name == "List" && args.len() == 1 => (args[0].clone(), false),
        TypeExpr::Generic { name, args } if name == "Slice" && args.len() == 1 => (args[0].clone(), true),
        other => {
            checker.push(
                iter.span(),
                format!("cannot iterate over `{other}` with `for ... in`; expected a range `a..b`, Array, List, or Slice"),
                None,
            );
            return;
        }
    };
    let before = checker.scope_state();
    if let Some(prev) = checker.locals.get(var)
        && prev.is_must
        && !checker.moved_ids.contains(&prev.id)
    {
        checker.push(
            span,
            format!("loop variable `{var}` cannot shadow unconsumed linear `must` value (bound at line {})", prev.span.line),
            None,
        );
    }
    let iter_diverged = std::mem::take(&mut checker.diverged_expr);
    let iter_origins = checker.iter_borrow_origins(iter, is_slice);
    push_loop_frame_with_origins(checker, iter_origins);
    let id = checker.next_binding_id;
    checker.next_binding_id += 1;
    let is_must = checker.table.is_must_type(&elem_ty);
    let binding = LocalBinding { id, ty: elem_ty.clone(), mutable: false, is_must, span, scope: checker.depth + 1 };
    checker.locals.insert(var.to_string(), binding);
    checker.note_handle_copy(id, &elem_ty, iter);
    let diverged = check_loop_body(checker, &before, None, body, span);
    finish_loop(checker, before, diverged, "for", span);
    checker.diverged_expr = iter_diverged;
}

/// `break` / `continue`: only inside a loop, never abandoning a loop-local `must` value and
/// never following the consumption of a `must` value bound outside the innermost loop.
///
/// `break` and `continue` leave the innermost loop through a path the loop's own
/// end-of-body check never sees, and that loop lies inside every enclosing loop, so any
/// `must` binding older than the innermost loop that was live at its entry and has been
/// moved on this path would be consumed again (or twice) by the next iteration.
// @sace-calls report_outer_must_moved_before_exit
pub(super) fn check_loop_exit(checker: &mut FnChecker<'_>, keyword: &str, span: Span) {
    let Some((watermark, defer_depth)) = checker.loop_stack.last().map(|frame| (frame.watermark, frame.defer_depth)) else {
        checker.push(span, format!("`{keyword}` is only valid inside a `while` or `for` loop"), None);
        return;
    };
    // @sace-calls check_outer_slices_against_defers
    checker.check_outer_slices_against_defers(defer_depth, watermark, span);
    report_outer_must_moved_before_exit(checker, keyword, span);
    // @sace-calls note_outer_moves_at_exit
    note_outer_moves_at_exit(checker, keyword, span);
    let leaked: Vec<(String, TypeExpr)> = checker
        .locals
        .iter()
        .filter(|(_, b)| b.is_must && b.id >= watermark && !checker.is_must_covered(b.id))
        .map(|(name, b)| (name.clone(), b.ty.clone()))
        .collect();
    for (name, ty) in leaked {
        checker.push(
            span,
            format!("`{keyword}` cannot abandon unconsumed linear `must` value `{name}: {ty}` created inside the loop"),
            Some(format!("consume `{name}` with `take {name}` before `{keyword}`")),
        );
    }
}

/// Non-linear bindings from before the innermost loop moved on this path: after the loop when
/// it is a `break`, or used again after the move by the next iteration when a `continue`.
fn note_outer_moves_at_exit(checker: &mut FnChecker<'_>, keyword: &str, span: Span) {
    let Some(frame) = checker.loop_stack.last() else { return };
    let moved: Vec<(String, u64)> = checker
        .locals
        .iter()
        .filter(|(_, b)| !b.is_must && b.id < frame.watermark && !frame.entry_moved.contains(&b.id) && checker.moved_ids.contains(&b.id))
        .map(|(name, b)| (name.clone(), b.id))
        .collect();
    if keyword == "break" {
        if let Some(frame) = checker.loop_stack.last_mut() {
            frame.break_moved.extend(moved.into_iter().map(|(_, id)| id));
        }
        return;
    }
    for (name, _) in moved {
        checker.push(
            span,
            format!("`{name}` is moved (`take`) inside a loop but bound before it: `continue` would use it again after the move"),
            Some(format!("move `{name}` after the loop, or `break` / `return` right after moving it")),
        );
    }
}

/// Reports outer `must` bindings, live at the innermost loop's entry, consumed before `keyword`.
fn report_outer_must_moved_before_exit(checker: &mut FnChecker<'_>, keyword: &str, span: Span) {
    let Some(frame) = checker.loop_stack.last() else {
        return;
    };
    let consumed: Vec<String> = checker
        .locals
        .iter()
        .filter(|(_, b)| {
            b.is_must
                && b.id < frame.watermark
                && !frame.entry_moved.contains(&b.id)
                && checker.moved_ids.contains(&b.id)
        })
        .map(|(name, _)| name.clone())
        .collect();
    for name in consumed {
        checker.push(
            span,
            format!("cannot consume outer linear `must` value `{name}` inside a loop before `{keyword}`"),
            Some(format!("consume `{name}` outside the loop, or `return` right after consuming it")),
        );
    }
}

/// A law or assertion allows a bounded predicate. Within that predicate or a
/// loop clause the enclosing function's effects and edit captures are unavailable.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum SpecContext {
    Predicate,
    Pure,
    /// An `old(...)` entry snapshot inside a pure specification: it may also allocate.
    Snapshot,
}

pub(super) fn check_spec_form(
    checker: &mut FnChecker<'_>, callee: &str, args: &[crate::ast::CallArg], span: Span,
) -> Option<TypeExpr> {
    let quantifier = matches!(callee, "$spec.forall" | "$spec.exists");
    if quantifier && !checker.in_contract && checker.spec.is_none() {
        checker.push(span, "forall and exists are spec-only (contracts, laws, invariants or assert)".to_string(), None);
    }
    let saved = (checker.spec, checker.in_contract, checker.locals.clone());
    checker.spec = Some(SpecContext::Pure);
    checker.in_contract = true;
    let bool_ty = TypeExpr::named("Bool");
    match args {
        [measure] if callee == "$spec.decreases" => {
            if let Some(ty) = checker.check_expr(&measure.expr) && integer_width(&ty).is_none() {
                checker.push(span, format!("decreases must be an integer, got {ty}"), None);
            }
        }
        [.., predicate] => {
            if let [lo, hi, _] = args
                && let Some(name) = &predicate.name
                && let Some(ty) = check_range_bounds(&callee[6..], checker, &lo.expr, &hi.expr, span)
            {
                let id = checker.next_binding_id;
                checker.next_binding_id += 1;
                checker.locals.insert(name.clone(), LocalBinding {
                    id, ty, mutable: false, is_must: false, span, scope: checker.depth,
                });
            }
            if let Some(ty) = checker.check_expr_expected(&predicate.expr, Some(&bool_ty)) && ty != bool_ty {
                checker.push(span, format!("{} must evaluate to Bool, got {ty}", &callee[6..]), None);
            }
        }
        [] => checker.push(span, "missing spec operand".to_string(), None),
    }
    (checker.spec, checker.in_contract, checker.locals) = saved;
    Some(if quantifier { bool_ty } else { TypeExpr::unit() })
}

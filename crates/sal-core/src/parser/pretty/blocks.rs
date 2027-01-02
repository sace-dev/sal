//! Block-shaped rendering for [`super`]: statements, statement blocks and `if` / `match` /
//! closure expressions, indented relative to column 0 (callers re-indent continuation lines).
//!
//! The parser turns the trailing `if` / `match` statement of every branch of an `if` / `match`
//! expression into a value (see `branch_stmt_to_expr`), so such a value prints bare there and an
//! expression `else if` chain stays flat: one `else if` per link and a single `end`, never a
//! staircase of nested `else` / `if` blocks that grows the nesting depth with every link.
//! Anywhere else an `if` / `match` expression statement is parenthesised, since bare it would
//! re-parse as an `if` / `match` statement.

use super::fibers::{fiber_end_line, format_fiber};
use super::{format_params, format_sal_string, render_expr, render_type};
use crate::ast::{Expr, MatchArm, Pattern, Stmt, TypeExpr};
use std::fmt::Write as _;

// @sace-calls format_match_arms
// @sace-calls format_value_block
// @sace-calls format_block
/// Renders a block-shaped expression (`if`, `match`, or a closure) with indentation relative to
/// column 0. Callers re-indent continuation lines to their own depth, so nested closures indent
/// correctly at any statement level.
pub(super) fn render_branch_expr(expr: &Expr) -> String {
    let mut out = String::new();
    match expr {
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            if let Expr::IfLet { pattern, .. } = expr {
                let _ = writeln!(out, "if let {} = {}", format_pattern(pattern), render_expr(cond));
            } else {
                let _ = writeln!(out, "if {}", render_expr(cond));
            }
            let (mut then_body, mut else_body) = (then_body, else_body);
            loop {
                format_value_block(&mut out, then_body, 2);
                match else_body.as_slice() {
                    [] => break,
                    [Stmt::Expr { expr: Expr::If { cond, then_body: next_then, else_body: next_else, .. }, .. }] => {
                        let _ = writeln!(out, "else if {}", render_expr(cond));
                        (then_body, else_body) = (next_then, next_else);
                    }
                    [Stmt::Expr { expr: Expr::IfLet { pattern, scrutinee, then_body: next_then, else_body: next_else, .. }, .. }] => {
                        let _ = writeln!(out, "else if let {} = {}", format_pattern(pattern), render_expr(scrutinee));
                        (then_body, else_body) = (next_then, next_else);
                    }
                    body => {
                        out.push_str("else\n");
                        format_value_block(&mut out, body, 2);
                        break;
                    }
                }
            }
        }
        Expr::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "match {}", render_expr(scrutinee));
            format_match_arms(&mut out, arms, 0, true);
        }
        Expr::Closure { params, ret_type, effects, body, .. } => {
            // A pure closure omits `effects none`; the parser defaults an absent clause to pure.
            let effects = if effects.is_pure() { String::new() } else { format!(" effects {effects}") };
            let ret = render_type(ret_type, !effects.is_empty());
            let _ = writeln!(out, "function({}) returns {ret}{effects} do", format_params(params));
            format_block(&mut out, body, 2);
        }
        Expr::Unsafe { body, .. } => {
            out.push_str("unsafe do\n");
            format_value_block(&mut out, body, 2);
        }
        _ => return render_expr(expr),
    }
    out.push_str("end");
    out
}

// @sace-calls format_block
// @sace-calls format_value_block
// @sace-calls format_pattern
/// The arms of a `match`; `value` for a `match` expression (see [`format_value_block`]).
fn format_match_arms(out: &mut String, arms: &[MatchArm], indent: usize, value: bool) {
    let pad = " ".repeat(indent);
    for arm in arms {
        if matches!(arm.pattern, Pattern::Wildcard) && arm.guard.is_none() {
            let _ = writeln!(out, "{pad}  else");
        } else if let Some(guard) = &arm.guard {
            let _ = writeln!(out, "{pad}  case {} if {}", format_pattern(&arm.pattern), render_expr(guard));
        } else {
            let _ = writeln!(out, "{pad}  case {}", format_pattern(&arm.pattern));
        }
        if value {
            format_value_block(out, &arm.body, indent + 4);
        } else {
            format_block(out, &arm.body, indent + 4);
        }
    }
}

// @sace-calls format_sal_string
pub(super) fn format_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Binding(name) => name.clone(),
        Pattern::Variant { name, patterns } if patterns.is_empty() => name.clone(),
        Pattern::Variant { name, patterns } => {
            let inner: Vec<String> = patterns.iter().map(format_pattern).collect();
            format!("{name}({})", inner.join(", "))
        }
        Pattern::Record { name, fields } => {
            let inner: Vec<String> = fields.iter().map(|(f, p)| format!("{f}: {}", format_pattern(p))).collect();
            format!("{name}({})", inner.join(", "))
        }
        Pattern::Int(n) => n.to_string(),
        Pattern::UInt128(n) => n.to_string(),
        Pattern::Bool(b) => b.to_string(),
        Pattern::Str(s) => format_sal_string(s),
        Pattern::Range { start, end, inclusive } => {
            format!("{start}{}{end}", if *inclusive { "..=" } else { ".." })
        }
        Pattern::Or(alts) => alts.iter().map(format_pattern).collect::<Vec<_>>().join(" | "),
    }
}

// @sace-calls format_block
/// The `then` / `else if` / `else` parts of an `if` statement (the caller writes `if` and `end`).
fn format_if_tail(out: &mut String, then_body: &[Stmt], else_body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    format_block(out, then_body, indent + 2);
    if let [Stmt::If { cond: elif_cond, then_body: elif_then, else_body: elif_else, .. }] = else_body {
        let _ = writeln!(out, "{pad}else if {}", render_expr(elif_cond).replace('\n', &format!("\n{pad}")));
        format_if_tail(out, elif_then, elif_else, indent);
    } else if let [Stmt::IfLet { pattern, scrutinee, then_body: elif_then, else_body: elif_else, .. }] = else_body {
        let _ = writeln!(out, "{pad}else if let {} = {}", format_pattern(pattern), render_expr(scrutinee).replace('\n', &format!("\n{pad}")));
        format_if_tail(out, elif_then, elif_else, indent);
    } else if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}else");
        format_block(out, else_body, indent + 2);
    }
}

fn if_tail_end_line(header_line: u32, then_body: &[Stmt], else_body: &[Stmt]) -> u32 {
    if let [Stmt::If { cond, then_body: next_then, else_body: next_else, span }
        | Stmt::IfLet { scrutinee: cond, then_body: next_then, else_body: next_else, span, .. }] = else_body
    {
        return if_tail_end_line(span.line.max(expr_end_line(cond)), next_then, next_else);
    }
    if let Some(last) = else_body.last() {
        return stmt_end_line(last);
    }
    then_body.last().map_or(header_line, stmt_end_line)
}

fn expr_if_tail_end_line(header_line: u32, then_body: &[Stmt], else_body: &[Stmt]) -> u32 {
    if let [Stmt::Expr { expr: Expr::If { cond, then_body: next_then, else_body: next_else, span }
        | Expr::IfLet { scrutinee: cond, then_body: next_then, else_body: next_else, span, .. }, .. }] = else_body
    {
        return expr_if_tail_end_line(span.line.max(expr_end_line(cond)), next_then, next_else);
    }
    if let Some(last) = else_body.last() {
        return stmt_end_line(last);
    }
    then_body.last().map_or(header_line, stmt_end_line)
}

pub(super) fn expr_end_line(expr: &Expr) -> u32 {
    let start = expr.span().line;
    if start == 0 {
        return 0;
    }
    match expr {
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) | Expr::Var(..) | Expr::GenericValue { .. } => start,
        Expr::UnitWrap { expr: e, .. }
        | Expr::Cast { expr: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. }
        | Expr::Old { expr: e, .. }
        | Expr::Try { expr: e, .. } => start.max(expr_end_line(e)),
        Expr::Binary { lhs, rhs, .. } => start.max(expr_end_line(lhs)).max(expr_end_line(rhs)),
        Expr::ChainedCmp { operands, .. } => {
            operands.iter().map(expr_end_line).fold(start, u32::max)
        }
        Expr::Call { args, .. } => {
            let args_end = args.iter().map(|a| a.span.line.max(expr_end_line(&a.expr))).max().unwrap_or(0);
            if args_end > start { args_end + 1 } else { start.max(args_end) }
        }
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            let base_end = start.max(expr_end_line(receiver));
            let args_end = args.iter().map(|a| a.span.line.max(expr_end_line(&a.expr))).max().unwrap_or(0);
            if args_end > base_end { args_end + 1 } else { base_end.max(args_end) }
        }
        Expr::ArrayLit { elements, .. } => {
            let elem_end = elements.iter().map(expr_end_line).max().unwrap_or(0);
            if elem_end > start { elem_end + 1 } else { start.max(elem_end) }
        }
        Expr::If { cond, then_body, else_body, .. }
        | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            expr_if_tail_end_line(start.max(expr_end_line(cond)), then_body, else_body) + 1
        }
        Expr::Match { scrutinee, arms, .. } => {
            arms.last().map_or(start.max(expr_end_line(scrutinee)), |a| a.body.last().map_or(a.span.line, stmt_end_line)) + 1
        }
        Expr::Closure { body, .. } | Expr::Unsafe { body, .. } => body.last().map_or(start, stmt_end_line) + 1,
    }
}

pub(super) fn stmt_end_line(stmt: &Stmt) -> u32 {
    let start = stmt.span().line;
    if start == 0 {
        return 0;
    }
    match stmt {
        Stmt::Let { value: e, .. } | Stmt::Return { value: Some(e), .. } | Stmt::Expr { expr: e, .. } => {
            start.max(expr_end_line(e))
        }
        Stmt::Assign { target, value, .. } => start.max(expr_end_line(target)).max(expr_end_line(value)),
        Stmt::If { cond, then_body, else_body, .. }
        | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => {
            if_tail_end_line(start.max(expr_end_line(cond)), then_body, else_body) + 1
        }
        Stmt::While { cond, body, .. } => body.last().map_or(start.max(expr_end_line(cond)), stmt_end_line) + 1,
        Stmt::ForRange { start: s, end: e, body, .. } => {
            body.last().map_or(start.max(expr_end_line(s)).max(expr_end_line(e)), stmt_end_line) + 1
        }
        Stmt::ForEach { iter, body, .. } => body.last().map_or(start.max(expr_end_line(iter)), stmt_end_line) + 1,
        Stmt::Match { scrutinee, arms, .. } => {
            arms.last().map_or(start.max(expr_end_line(scrutinee)), |a| a.body.last().map_or(a.span.line, stmt_end_line)) + 1
        }
        Stmt::Defer { body, .. } => body.last().map_or(start, stmt_end_line),
        Stmt::Unsafe { body, .. } => body.last().map_or(start, stmt_end_line) + 1,
        // @sace-calls fiber_end_line
        Stmt::Fiber(fiber) => fiber_end_line(fiber),
        Stmt::Return { value: None, .. } | Stmt::Break(_) | Stmt::Continue(_) => start,
    }
}

// @sace-calls format_block
// @sace-calls stmt_end_line
/// A branch body of an `if` / `match` expression: its trailing `if` / `match` value prints bare,
/// as the statement the parser turns back into that value.
fn format_value_block(out: &mut String, body: &[Stmt], indent: usize) {
    if let Some((Stmt::Expr { expr: tail @ (Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. }), .. }, init)) = body.split_last() {
        format_block(out, init, indent);
        if let Some(prev) = init.last() {
            let prev_end = stmt_end_line(prev);
            let next_start = tail.span().line;
            if prev_end > 0 && next_start > prev_end.saturating_add(1) {
                out.push('\n');
            }
        }
        let pad = " ".repeat(indent);
        let _ = writeln!(out, "{pad}{}", render_expr(tail).replace('\n', &format!("\n{pad}")));
    } else {
        format_block(out, body, indent);
    }
}

// @sace-calls format_record_take_line
// @sace-calls format_stmt
// @sace-calls stmt_end_line
pub(super) fn format_block(out: &mut String, body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    let mut idx = 0;
    let mut prev_end: Option<u32> = None;
    while idx < body.len() {
        let next_start = body[idx].span().line;
        if let Some(end) = prev_end
            && end > 0
            && next_start > end.saturating_add(1)
        {
            out.push('\n');
        }
        if let Stmt::Let { is_take, name, ty: Some(record), value, .. } = &body[idx] && name.starts_with("$take") {
            let consumed = format_record_take_line(out, &pad, "", *is_take, name, record, value, &body[idx + 1..]);
            prev_end = Some(stmt_end_line(&body[idx]));
            idx += 1 + consumed;
        } else {
            format_stmt(out, &body[idx], indent);
            prev_end = Some(stmt_end_line(&body[idx]));
            idx += 1;
        }
    }
}

// @sace-calls format_record_take_line
// @sace-calls format_if_tail
// @sace-calls format_match_arms
fn format_stmt(out: &mut String, stmt: &Stmt, indent: usize) {
    let pad = " ".repeat(indent);
    // Multi-line `if`/`match` expressions continue at the statement's indentation.
    let render_expr = |e: &Expr| render_expr(e).replace('\n', &format!("\n{pad}"));
    match stmt {
        Stmt::Let { mutable, is_take, name, ty, value, .. } => {
            let keyword = if *mutable { "var" } else { "let" };
            let t = ty.as_ref().map(|t| format!(": {}", render_type(t, false))).unwrap_or_default();
            let take_kw = if *is_take { "take " } else { "" };
            let _ = writeln!(out, "{pad}{keyword} {name}{t} = {take_kw}{}", render_expr(value));
        }
        Stmt::Assign { target, value, .. } => {
            let _ = writeln!(out, "{pad}{} = {}", render_expr(target), render_expr(value));
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "{pad}if {}", render_expr(cond));
            format_if_tail(out, then_body, else_body, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::IfLet { pattern, scrutinee, then_body, else_body, .. } => {
            let _ = writeln!(out, "{pad}if let {} = {}", format_pattern(pattern), render_expr(scrutinee));
            format_if_tail(out, then_body, else_body, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::While { cond, body, .. } => {
            let _ = writeln!(out, "{pad}while {}", render_expr(cond));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::ForRange { var, start, end, inclusive, body, .. } => {
            let op = if *inclusive { "..=" } else { ".." };
            let _ = writeln!(out, "{pad}for {var} in {}{op}{}", render_expr(start), render_expr(end));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::ForEach { var, iter, body, .. } => {
            let _ = writeln!(out, "{pad}for {var} in {}", render_expr(iter));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Defer { is_block, body, .. } => {
            if *is_block {
                let _ = writeln!(out, "{pad}defer do");
                format_block(out, body, indent + 2);
                let _ = writeln!(out, "{pad}end");
            } else if let Some((Stmt::Let { is_take, name, ty: Some(record), value, .. }, rest)) = body.split_first()
                && name.starts_with("$take")
            {
                format_record_take_line(out, &pad, "defer ", *is_take, name, record, value, rest);
            } else if let [inner] = body.as_slice() {
                let mut text = String::new();
                format_stmt(&mut text, inner, 0);
                let _ = writeln!(out, "{pad}defer {}", text.trim_end().replace('\n', &format!("\n{pad}")));
            } else {
                for inner in body { format_stmt(out, inner, indent); }
            }
        }
        // @sace-calls format_fiber
        Stmt::Fiber(fiber) => format_fiber(out, fiber, indent),
        Stmt::Break(_) => { let _ = writeln!(out, "{pad}break"); }
        Stmt::Continue(_) => { let _ = writeln!(out, "{pad}continue"); }
        Stmt::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "{pad}match {}", render_expr(scrutinee));
            format_match_arms(out, arms, indent, false);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Return { value: Some(e), .. } => { let _ = writeln!(out, "{pad}return {}", render_expr(e)); }
        Stmt::Return { value: None, .. } => { let _ = writeln!(out, "{pad}return"); }
        Stmt::Unsafe { body, .. } => {
            let _ = writeln!(out, "{pad}unsafe do");
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        // Bare, an `if` / `match` / `unsafe do` expression statement would re-parse as a statement.
        Stmt::Expr { expr: e @ (Expr::If { .. } | Expr::IfLet { .. } | Expr::Match { .. } | Expr::Unsafe { .. }), .. } => { let _ = writeln!(out, "{pad}({})", render_expr(e)); }
        Stmt::Expr { expr, .. } => { let _ = writeln!(out, "{pad}{}", render_expr(expr)); }
    }
}

// @sace-calls record_pattern_fields
#[allow(clippy::too_many_arguments)]
fn format_record_take_line(
    out: &mut String, pad: &str, prefix: &str, is_take: bool, name: &str, record: &TypeExpr, value: &Expr, rest: &[Stmt],
) -> usize {
    let (fields, count) = record_pattern_fields(name, rest);
    let value = render_expr(value).replace('\n', &format!("\n{pad}"));
    let take_kw = if is_take { "take " } else { "" };
    let _ = writeln!(out, "{pad}{prefix}let {record}({fields}) = {take_kw}{value}");
    count
}

/// The field list of the record pattern whose move binding is `temp`, read back from the
/// projections that follow it, and how many statements they span. A projection into another
/// private move binding is a nested pattern (`inner: Inner(t)`) and its expansion follows it.
fn record_pattern_fields(temp: &str, rest: &[Stmt]) -> (String, usize) {
    let mut fields = Vec::new();
    let mut count = 0;
    while let Some(Stmt::Let { mutable, name: binding, ty, value: Expr::FieldAccess { base, field, .. }, .. }) = rest.get(count) {
        if !matches!(base.as_ref(), Expr::Var(n, _) if n == temp) { break; }
        count += 1;
        if let (true, Some(record)) = (binding.starts_with("$take"), ty) {
            let (inner, used) = record_pattern_fields(binding, &rest[count..]);
            if field.starts_with('$') {
                fields.push(format!("{record}({inner})"));
            } else {
                fields.push(format!("{field}: {record}({inner})"));
            }
            count += used;
            continue;
        }
        let dest = if binding.starts_with("$ignore") { "_" } else { binding };
        let var_kw = if *mutable { "var " } else { "" };
        fields.push(if dest == field {
            format!("{var_kw}{field}")
        } else {
            format!("{field}: {var_kw}{dest}")
        });
    }
    (fields.join(", "), count)
}

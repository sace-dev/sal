//! Block-shaped rendering for [`super`]: statements, statement blocks and `if` / `match` /
//! closure expressions, indented relative to column 0 (callers re-indent continuation lines).
//!
//! The parser turns the trailing `if` / `match` statement of every branch of an `if` / `match`
//! expression into a value (see `branch_stmt_to_expr`), so such a value prints bare there and an
//! expression `else if` chain stays flat: one `else if` per link and a single `end`, never a
//! staircase of nested `else` / `if` blocks that grows the nesting depth with every link.
//! Anywhere else an `if` / `match` expression statement is parenthesised, since bare it would
//! re-parse as an `if` / `match` statement.

use super::{format_params, render_expr, render_type};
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
        Expr::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "if {}", render_expr(cond));
            let (mut then_body, mut else_body) = (then_body, else_body);
            loop {
                format_value_block(&mut out, then_body, 2);
                match else_body.as_slice() {
                    [] => break,
                    [Stmt::Expr { expr: Expr::If { cond, then_body: next_then, else_body: next_else, .. }, .. }] => {
                        let _ = writeln!(out, "else if {}", render_expr(cond));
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
        if matches!(arm.pattern, Pattern::Wildcard) {
            let _ = writeln!(out, "{pad}  else");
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

fn format_pattern(pattern: &Pattern) -> String {
    match pattern {
        Pattern::Wildcard => "_".to_string(),
        Pattern::Variant { name, bindings } if bindings.is_empty() => name.clone(),
        Pattern::Variant { name, bindings } => format!("{name}({})", bindings.join(", ")),
        Pattern::Int(n) => n.to_string(),
        Pattern::UInt128(n) => n.to_string(),
        Pattern::Bool(b) => b.to_string(),
    }
}

// @sace-calls format_block
/// The `then` / `else if` / `else` parts of an `if` statement (the caller writes `if` and `end`).
fn format_if_tail(out: &mut String, then_body: &[Stmt], else_body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    format_block(out, then_body, indent + 2);
    if let [Stmt::If { cond: elif_cond, then_body: elif_then, else_body: elif_else, .. }] = else_body {
        let _ = writeln!(out, "{pad}else if {}", render_expr(elif_cond));
        format_if_tail(out, elif_then, elif_else, indent);
    } else if !else_body.is_empty() {
        let _ = writeln!(out, "{pad}else");
        format_block(out, else_body, indent + 2);
    }
}

// @sace-calls format_block
/// A branch body of an `if` / `match` expression: its trailing `if` / `match` value prints bare,
/// as the statement the parser turns back into that value.
fn format_value_block(out: &mut String, body: &[Stmt], indent: usize) {
    if let Some((Stmt::Expr { expr: tail @ (Expr::If { .. } | Expr::Match { .. }), .. }, init)) = body.split_last() {
        format_block(out, init, indent);
        let pad = " ".repeat(indent);
        let _ = writeln!(out, "{pad}{}", render_expr(tail).replace('\n', &format!("\n{pad}")));
    } else {
        format_block(out, body, indent);
    }
}

// @sace-calls format_record_take_line
// @sace-calls format_stmt
pub(super) fn format_block(out: &mut String, body: &[Stmt], indent: usize) {
    let pad = " ".repeat(indent);
    let mut idx = 0;
    while idx < body.len() {
        if let Stmt::Let { name, ty: Some(record), value, .. } = &body[idx] && name.starts_with("$take") {
            idx += 1 + format_record_take_line(out, &pad, "", name, record, value, &body[idx + 1..]);
        } else {
            format_stmt(out, &body[idx], indent);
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
        Stmt::Let { mutable, name, ty, value, .. } => {
            let keyword = if *mutable { "var" } else { "let" };
            let t = ty.as_ref().map(|t| format!(": {}", render_type(t, false))).unwrap_or_default();
            let _ = writeln!(out, "{pad}{keyword} {name}{t} = {}", render_expr(value));
        }
        Stmt::Assign { target, value, .. } => {
            let _ = writeln!(out, "{pad}{} = {}", render_expr(target), render_expr(value));
        }
        Stmt::If { cond, then_body, else_body, .. } => {
            let _ = writeln!(out, "{pad}if {}", render_expr(cond));
            format_if_tail(out, then_body, else_body, indent);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::While { cond, body, .. } => {
            let _ = writeln!(out, "{pad}while {}", render_expr(cond));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::ForRange { var, start, end, body, .. } => {
            let _ = writeln!(out, "{pad}for {var} in {}..{}", render_expr(start), render_expr(end));
            format_block(out, body, indent + 2);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Defer { body, .. } => {
            if let Some((Stmt::Let { name, ty: Some(record), value, .. }, rest)) = body.split_first()
                && name.starts_with("$take")
            {
                format_record_take_line(out, &pad, "defer ", name, record, value, rest);
            } else if let [inner] = body.as_slice() {
                let mut text = String::new();
                format_stmt(&mut text, inner, 0);
                let _ = writeln!(out, "{pad}defer {}", text.trim_end().replace('\n', &format!("\n{pad}")));
            } else {
                for inner in body { format_stmt(out, inner, indent); }
            }
        }
        Stmt::Break(_) => { let _ = writeln!(out, "{pad}break"); }
        Stmt::Continue(_) => { let _ = writeln!(out, "{pad}continue"); }
        Stmt::Match { scrutinee, arms, .. } => {
            let _ = writeln!(out, "{pad}match {}", render_expr(scrutinee));
            format_match_arms(out, arms, indent, false);
            let _ = writeln!(out, "{pad}end");
        }
        Stmt::Return { value: Some(e), .. } => { let _ = writeln!(out, "{pad}return {}", render_expr(e)); }
        Stmt::Return { value: None, .. } => { let _ = writeln!(out, "{pad}return"); }
        // Bare, an `if` / `match` expression statement would re-parse as a statement.
        Stmt::Expr { expr: e @ (Expr::If { .. } | Expr::Match { .. }), .. } => { let _ = writeln!(out, "{pad}({})", render_expr(e)); }
        Stmt::Expr { expr, .. } => { let _ = writeln!(out, "{pad}{}", render_expr(expr)); }
    }
}

// @sace-calls record_pattern_fields
fn format_record_take_line(
    out: &mut String, pad: &str, prefix: &str, name: &str, record: &TypeExpr, value: &Expr, rest: &[Stmt],
) -> usize {
    let (fields, count) = record_pattern_fields(name, rest);
    let value = render_expr(value).replace('\n', &format!("\n{pad}"));
    let _ = writeln!(out, "{pad}{prefix}let {record}({fields}) = take {value}");
    count
}

/// The field list of the record pattern whose move binding is `temp`, read back from the
/// projections that follow it, and how many statements they span. A projection into another
/// private move binding is a nested pattern (`inner: Inner(t)`) and its expansion follows it.
fn record_pattern_fields(temp: &str, rest: &[Stmt]) -> (String, usize) {
    let mut fields = Vec::new();
    let mut count = 0;
    while let Some(Stmt::Let { name: binding, ty, value: Expr::FieldAccess { base, field, .. }, .. }) = rest.get(count) {
        if !matches!(base.as_ref(), Expr::Var(n, _) if n == temp) { break; }
        count += 1;
        if let (true, Some(record)) = (binding.starts_with("$take"), ty) {
            let (inner, used) = record_pattern_fields(binding, &rest[count..]);
            fields.push(format!("{field}: {record}({inner})"));
            count += used;
            continue;
        }
        let dest = if binding.starts_with("$ignore") { "_" } else { binding };
        fields.push(if dest == field { field.clone() } else { format!("{field}: {dest}") });
    }
    (fields.join(", "), count)
}

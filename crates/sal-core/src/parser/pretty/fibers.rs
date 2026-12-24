//! Printing of `scope`, `spawn` and `select`, in the layout of `sal3 fmt`.

use super::blocks::{expr_end_line, format_block, stmt_end_line};
use super::format_call_args;
use crate::ast::{FiberArm, FiberKind, FiberStmt};
use std::fmt::Write as _;

fn arm_end_line(arm: &FiberArm) -> u32 {
    let head = arm.args.iter().map(|arg| arg.span.line.max(expr_end_line(&arg.expr))).fold(arm.span.line, u32::max);
    arm.body.last().map_or(head, stmt_end_line)
}

/// The line of the `end` that closes `fiber`, as far as the spans tell.
// @sace-calls arm_end_line
pub(super) fn fiber_end_line(fiber: &FiberStmt) -> u32 {
    fiber.arms.last().map_or(fiber.span.line, arm_end_line) + 1
}

pub(super) fn format_fiber(out: &mut String, fiber: &FiberStmt, indent: usize) {
    let pad = " ".repeat(indent);
    if fiber.kind == FiberKind::Select {
        let _ = writeln!(out, "{pad}select");
    }
    for arm in &fiber.arms {
        let args = format_call_args(&arm.args).replace('\n', &format!("\n{pad}"));
        let binding = arm.binding.as_deref().unwrap_or_default();
        let _ = match fiber.kind {
            FiberKind::Scope => writeln!(out, "{pad}scope {binding} do"),
            FiberKind::Spawn => writeln!(out, "{pad}spawn({args}) do"),
            FiberKind::Select => {
                let list = if arm.wait.arity() > 0 { format!("({args})") } else { String::new() };
                let bound = if binding.is_empty() { String::new() } else { format!(" => {binding}") };
                writeln!(out, "{pad}  case {}{list}{bound}", arm.wait.word())
            }
        };
        format_block(out, &arm.body, if fiber.kind == FiberKind::Select { indent + 4 } else { indent + 2 });
    }
    let _ = writeln!(out, "{pad}end");
}

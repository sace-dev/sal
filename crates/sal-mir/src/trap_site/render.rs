//! SAL-like source rendering of `SAL-MIR` expressions for trap-site details (see
//! [`super`]): `a + b`, `arrayGet(v.slots, i)`, `amount as Int32`, `requires x >= 0`.
//!
//! Operators are parenthesized by precedence (left-associative; bitwise operators only nest
//! parenthesized), a unary, cast or field base operand by shape. Locals print by source name
//! (`x.2`, a shadowing rebind, is `x`; an `old(..)` snapshot is `old(…)`), aggregate
//! constructors elide their fields, and a detail longer than [`MAX_DETAIL`] chars is cut.

use crate::mir::refs::expr_children;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirPlace, MirType};
use sal_core::ast::{BinOp, UnaryOp};
use std::fmt::Write as _;

/// Longest rendered detail in chars (a longer one is cut and ends in `…`).
const MAX_DETAIL: usize = 96;

/// Deepest rendered expression nesting (deeper operands render as `…`).
const MAX_DEPTH: usize = 8;

/// `detail` cut to [`MAX_DETAIL`] chars.
pub(super) fn clip(detail: String) -> String {
    if detail.chars().count() <= MAX_DETAIL {
        return detail;
    }
    let mut cut: String = detail.chars().take(MAX_DETAIL - 1).collect();
    cut.push('…');
    cut
}

/// Source name of `SAL-MIR` local `name`: `x.2` (a shadowing rebind) is `x`, an `old(..)`
/// snapshot is `old(…)`.
pub(super) fn local_text(name: &str) -> String {
    let base = match name.rsplit_once('.') {
        Some((base, n)) if !base.is_empty() && n.bytes().all(|b| b.is_ascii_digit()) => base,
        _ => name,
    };
    if base == "old" { "old(…)".to_string() } else { base.trim_start_matches('$').to_string() }
}

// @sace-calls local_text
/// `x.a.b` of a place.
pub(super) fn place_text(place: &MirPlace) -> String {
    let mut out = local_text(&place.local);
    for field in &place.fields {
        out.push('.');
        out.push_str(field);
    }
    out
}

/// SAL name of a cast target type.
fn type_text(ty: &MirType) -> &'static str {
    match ty {
        MirType::Int(w) => w.type_name(),
        MirType::Float32 => "Float32",
        MirType::Float64 => "Float64",
        MirType::Decimal => "Decimal",
        MirType::Bool => "Bool",
        MirType::String => "String",
        _ => "…",
    }
}

// @sace-calls write_expr
// @sace-calls clip
/// A `SAL-MIR` expression in SAL-like source syntax (`a + b`, `arrayGet(v.slots, i)`).
#[must_use]
pub fn render_expr(e: &MirExpr) -> String {
    let mut out = String::new();
    write_expr(&mut out, e, 0);
    clip(out)
}

// @sace-calls write_expr
fn write_args(out: &mut String, name: &str, args: &[&MirExpr], depth: usize) {
    out.push_str(name);
    out.push('(');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        write_expr(out, a, depth + 1);
    }
    out.push(')');
}

/// Binding strength of a binary operator (higher binds tighter).
const fn precedence(op: BinOp) -> u8 {
    match op {
        BinOp::Implies => 1,
        BinOp::Or => 2,
        BinOp::And => 3,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => 4,
        BinOp::BitOr | BinOp::BitXor | BinOp::BitAnd | BinOp::Shl | BinOp::Shr => 5,
        BinOp::Add | BinOp::Sub => 6,
        BinOp::Mul | BinOp::Div | BinOp::Rem => 7,
    }
}

// @sace-calls precedence
/// `true` when `e` needs parentheses as an operand: as operand `rhs` (or the left one) of a
/// binary `parent`, unless it binds tighter (bitwise operators only nest parenthesized); always
/// for a unary or cast, and for any operator under a unary, a cast or a field access (`None`).
fn needs_parens(e: &MirExpr, parent: Option<(BinOp, bool)>) -> bool {
    match (&e.kind, parent) {
        (MirExprKind::Binary { op, .. }, Some((p, rhs))) => {
            let (child, outer) = (precedence(*op), precedence(p));
            child < outer || (child == outer && (rhs || op.is_bitwise() || *op != p))
        }
        (MirExprKind::Binary { .. } | MirExprKind::Unary { .. } | MirExprKind::Cast(_), _) => true,
        _ => false,
    }
}

// @sace-calls write_expr
// @sace-calls needs_parens
fn write_operand(out: &mut String, e: &MirExpr, depth: usize, parent: Option<(BinOp, bool)>) {
    if needs_parens(e, parent) {
        out.push('(');
        write_expr(out, e, depth + 1);
        out.push(')');
    } else {
        write_expr(out, e, depth + 1);
    }
}

/// `camelCase` of a `Debug` operator name (`SliceGet` -> `sliceGet`).
fn camel(op: &impl std::fmt::Debug) -> String {
    let name = format!("{op:?}");
    let mut chars = name.chars();
    chars.next().map(|c| c.to_ascii_lowercase().to_string() + chars.as_str()).unwrap_or_default()
}

// @sace-calls write_args
// @sace-calls write_operand
// @sace-calls local_text
// @sace-calls place_text
// @sace-calls type_text
// @sace-calls camel
// @sace-calls expr_children
fn write_expr(out: &mut String, e: &MirExpr, depth: usize) {
    if depth > MAX_DEPTH {
        out.push('…');
        return;
    }
    let kids = expr_children(e);
    match &e.kind {
        MirExprKind::Int(n) => { let _ = write!(out, "{n}"); }
        MirExprKind::Float(f) => { let _ = write!(out, "{f}"); }
        MirExprKind::Bool(b) => { let _ = write!(out, "{b}"); }
        MirExprKind::Str(s) => { let _ = write!(out, "{s:?}"); }
        MirExprKind::DecLit(raw) => out.push_str(raw),
        MirExprKind::Zero => out.push('0'),
        MirExprKind::Local(name) => out.push_str(&local_text(name)),
        MirExprKind::Field { base, field } => {
            write_operand(out, base, depth, None);
            out.push('.');
            out.push_str(field);
        }
        MirExprKind::Unary { op, operand } => {
            out.push_str(match op { UnaryOp::Neg => "-", UnaryOp::Not => "not ", UnaryOp::BitNot => "~" });
            write_operand(out, operand, depth, None);
        }
        MirExprKind::Binary { op, lhs, rhs } => {
            write_operand(out, lhs, depth, Some((*op, false)));
            let _ = write!(out, " {op} ");
            write_operand(out, rhs, depth, Some((*op, true)));
        }
        MirExprKind::Cast(inner) => {
            write_operand(out, inner, depth, None);
            let _ = write!(out, " as {}", type_text(&e.ty));
        }
        MirExprKind::Call { callee, args } => {
            out.push_str(callee);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                match a {
                    MirArg::Value(v) => write_expr(out, v, depth + 1),
                    MirArg::Place(p) => { let _ = write!(out, "edit {}", place_text(p)); }
                }
            }
            out.push(')');
        }
        MirExprKind::Runtime { symbol, .. } => write_args(out, symbol, &kids, depth),
        MirExprKind::ArrayGet { .. } => write_args(out, "arrayGet", &kids, depth),
        MirExprKind::Rotate { left, .. } => write_args(out, if *left { "rotateLeft" } else { "rotateRight" }, &kids, depth),
        MirExprKind::Wrapping { op, .. } => write_args(out, &format!("wrapping{op:?}"), &kids, depth),
        MirExprKind::BitCount(kind, _) => write_args(out, &camel(kind), &kids, depth),
        MirExprKind::OwnNew(_) => write_args(out, "own", &kids, depth),
        MirExprKind::Unbox { .. } => write_args(out, "unbox", &kids, depth),
        MirExprKind::DeepClone(_) => write_args(out, "deepClone", &kids, depth),
        MirExprKind::View { op, .. } => write_args(out, &camel(op), &kids, depth),
        MirExprKind::FloatMath { op, .. } => write_args(out, &camel(op), &kids, depth),
        MirExprKind::Record { name, .. } => { let _ = write!(out, "{name}(…)"); }
        MirExprKind::Variant { choice, .. } => { let _ = write!(out, "{choice}(…)"); }
        MirExprKind::ArrayLit(_) => out.push_str("[…]"),
    }
}

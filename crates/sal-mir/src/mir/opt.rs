//! `SAL-MIR` optimization passes: checked constant folding (never folds an overflowing,
//! dividing-by-zero, out-of-range shift / rotate, or out-of-range constant — those keep their
//! runtime trap), constant branch / empty-loop elimination, and dead code after `return`,
//! `break`, and `continue`.

use super::refs::expr_children_mut;
use super::verify::verify_mir;
use super::{MirError, MirExpr, MirExprKind, MirModule, MirPattern, MirStmt, MirType};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;

fn stmt_terminates(stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => true,
        MirStmt::If { then_body, else_body, .. } => block_terminates(then_body) && block_terminates(else_body),
        MirStmt::Match { arms, .. } => {
            arms.iter().any(|a| a.pattern == MirPattern::Wildcard) && arms.iter().all(|a| block_terminates(&a.body))
        }
        _ => false,
    }
}

// @sace-calls stmt_terminates
/// `true` if control never falls off the end of `stmts`.
pub(super) fn block_terminates(stmts: &[MirStmt]) -> bool {
    stmts.last().is_some_and(stmt_terminates)
}

fn const_truth(e: &MirExpr) -> Option<bool> {
    match e.kind {
        MirExprKind::Bool(b) => Some(b),
        MirExprKind::Int(n) => Some(n != 0),
        _ => None,
    }
}

// @sace-calls fold_stmt
/// Fold constant integer / float / bool operations and constant branches in place.
pub fn fold_constants(body: &mut Vec<MirStmt>) {
    for stmt in std::mem::take(body) {
        if block_terminates(body) {
            break;
        }
        fold_stmt(stmt, body);
    }
}

// @sace-calls fold_expr
fn fold_stmt(stmt: MirStmt, out: &mut Vec<MirStmt>) {
    match stmt {
        MirStmt::Let { name, ty, mut value } => {
            fold_expr(&mut value);
            out.push(MirStmt::Let { name, ty, value });
        }
        MirStmt::Assign { place, mut value } => {
            fold_expr(&mut value);
            out.push(MirStmt::Assign { place, value });
        }
        MirStmt::If { mut cond, mut then_body, mut else_body } => {
            fold_expr(&mut cond);
            fold_constants(&mut then_body);
            fold_constants(&mut else_body);
            match const_truth(&cond) {
                Some(true) => out.extend(then_body),
                Some(false) => out.extend(else_body),
                None => out.push(MirStmt::If { cond, then_body, else_body }),
            }
        }
        MirStmt::While { mut cond, mut body } => {
            fold_expr(&mut cond);
            fold_constants(&mut body);
            if const_truth(&cond) != Some(false) {
                out.push(MirStmt::While { cond, body });
            }
        }
        MirStmt::Match { mut scrutinee, mut arms } => {
            fold_expr(&mut scrutinee);
            for arm in &mut arms {
                fold_constants(&mut arm.body);
            }
            out.push(MirStmt::Match { scrutinee, arms });
        }
        MirStmt::TrapIf { mut cond, code } => {
            fold_expr(&mut cond);
            if const_truth(&cond) != Some(false) {
                out.push(MirStmt::TrapIf { cond, code });
            }
        }
        MirStmt::ForRange { var, ty, mut start, mut end, mut body } => {
            fold_expr(&mut start);
            fold_expr(&mut end);
            fold_constants(&mut body);
            // Only in-range constants fold; an out-of-range bound keeps the loop (and its checks).
            if let (MirExprKind::Int(a), MirExprKind::Int(b), MirType::Int(w)) = (&start.kind, &end.kind, &ty)
                && w.in_range(*a)
                && w.in_range(*b)
                && a >= b
                && super::for_head(&body).0.is_empty()
            {
                return;
            }
            out.push(MirStmt::ForRange { var, ty, start, end, body });
        }
        MirStmt::ArraySet { place, mut index, mut value } => {
            fold_expr(&mut index);
            fold_expr(&mut value);
            out.push(MirStmt::ArraySet { place, index, value });
        }
        MirStmt::Return(mut value) => {
            if let Some(v) = &mut value {
                fold_expr(v);
            }
            out.push(MirStmt::Return(value));
        }
        MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => out.push(stmt),
        MirStmt::Expr(mut e) => {
            fold_expr(&mut e);
            out.push(MirStmt::Expr(e));
        }
    }
}

// @sace-calls fold_binary
// @sace-calls fold_cast
// @sace-calls fold_unary
// @sace-calls fold_bitwise
// @sace-calls fold_rotate
// @sace-calls fold_popcount
// @sace-calls expr_children_mut
fn fold_expr(e: &mut MirExpr) {
    expr_children_mut(e).into_iter().for_each(fold_expr);
    // The positive upper half of UInt128 has no signed literal node.
    // Leave operations producing it intact rather than creating a negative literal.
    if e.ty == MirType::Int(IntWidth::UInt128) {
        return;
    }
    let folded = match &e.kind {
        MirExprKind::Unary { op, operand } => fold_unary(*op, operand),
        MirExprKind::Binary { op, lhs, rhs } if op.is_bitwise() => fold_bitwise(*op, lhs, rhs),
        MirExprKind::Rotate { left, value, count } => fold_rotate(*left, value, count),
        MirExprKind::BitCount(kind, value) => fold_popcount(*kind, value),
        MirExprKind::Wrapping { op, lhs, rhs } => match (&lhs.kind, &rhs.kind, &lhs.ty) {
            (MirExprKind::Int(a), MirExprKind::Int(b), MirType::Int(w)) => {
                let (ua, ub) = (to_bits(*a, *w), to_bits(*b, *w));
                let raw = match op {
                    crate::mir::WrapOp::Add => ua.wrapping_add(ub),
                    crate::mir::WrapOp::Sub => ua.wrapping_sub(ub),
                    crate::mir::WrapOp::Mul => ua.wrapping_mul(ub),
                };
                Some(MirExprKind::Int(from_bits(raw, *w)))
            }
            _ => None,
        },
        MirExprKind::Binary { op, lhs, rhs } => fold_binary(*op, lhs, rhs),
        MirExprKind::Cast(inner) => fold_cast(inner, &e.ty),
        _ => None,
    };
    if let Some(kind) = folded {
        e.kind = kind;
    }
}

#[allow(clippy::cast_possible_truncation)]
fn round_f32(v: f64) -> f64 {
    f64::from(v as f32)
}

fn fold_unary(op: UnaryOp, operand: &MirExpr) -> Option<MirExprKind> {
    match (op, &operand.kind, &operand.ty) {
        (UnaryOp::Not, MirExprKind::Bool(b), _) => Some(MirExprKind::Bool(!b)),
        (UnaryOp::Not, MirExprKind::Int(n), _) => Some(MirExprKind::Bool(*n == 0)),
        (UnaryOp::Neg, MirExprKind::Int(n), MirType::Int(w)) if w.is_signed() && w.in_range(*n) => {
            w.checked_sub(0, *n).ok().map(MirExprKind::Int)
        }
        (UnaryOp::Neg, MirExprKind::Float(f), MirType::Float32 | MirType::Float64) => Some(MirExprKind::Float(-f)),
        (UnaryOp::BitNot, MirExprKind::Int(n), MirType::Int(w)) if w.in_range(*n) => Some(MirExprKind::Int(from_bits(!to_bits(*n, *w), *w))),
        _ => None,
    }
}

fn compare<T: PartialOrd>(op: BinOp, a: &T, b: &T) -> Option<bool> {
    Some(match op {
        BinOp::Eq => a == b,
        BinOp::Ne => a != b,
        BinOp::Lt => a < b,
        BinOp::Le => a <= b,
        BinOp::Gt => a > b,
        BinOp::Ge => a >= b,
        _ => return None,
    })
}

fn fold_binary(op: BinOp, l: &MirExpr, r: &MirExpr) -> Option<MirExprKind> {
    match (&l.kind, &r.kind, &l.ty) {
        (MirExprKind::Int(a), MirExprKind::Int(b), MirType::Int(w)) => {
            let (a, b) = (*a, *b);
            if !w.in_range(a) || !w.in_range(b) {
                return None;
            }
            let value = match op {
                BinOp::Add => w.checked_add(a, b),
                BinOp::Sub => w.checked_sub(a, b),
                BinOp::Mul => w.checked_mul(a, b),
                BinOp::Div | BinOp::Rem if b == 0 || (w.is_signed() && a == w.min_val() && b == -1) => return None,
                BinOp::Div => w.checked_div(a, b),
                BinOp::Rem => w.checked_rem(a, b),
                _ => return compare(op, &a, &b).map(MirExprKind::Bool),
            };
            value.ok().filter(|v| w.in_range(*v)).map(MirExprKind::Int)
        }
        (MirExprKind::Float(a), MirExprKind::Float(b), ty @ (MirType::Float32 | MirType::Float64)) => {
            let (a, b) = (*a, *b);
            let value = match op {
                BinOp::Add => a + b,
                BinOp::Sub => a - b,
                BinOp::Mul => a * b,
                BinOp::Div => a / b,
                _ => return compare(op, &a, &b).map(MirExprKind::Bool),
            };
            Some(MirExprKind::Float(if *ty == MirType::Float32 { round_f32(value) } else { value }))
        }
        (MirExprKind::Bool(a), MirExprKind::Bool(b), _) => match op {
            BinOp::And => Some(MirExprKind::Bool(*a && *b)),
            BinOp::Or => Some(MirExprKind::Bool(*a || *b)),
            BinOp::Eq | BinOp::Ne => compare(op, a, b).map(MirExprKind::Bool),
            _ => None,
        },
        _ => None,
    }
}

fn fold_cast(inner: &MirExpr, dst: &MirType) -> Option<MirExprKind> {
    match (&inner.kind, &inner.ty, dst) {
        (MirExprKind::Int(n), MirType::Int(sw), MirType::Int(dw)) if sw.in_range(*n) && dw.in_range(*n) => {
            Some(MirExprKind::Int(*n))
        }
        (MirExprKind::Int(n), MirType::Int(sw), MirType::Bool) if sw.in_range(*n) => Some(MirExprKind::Bool(*n != 0)),
        (MirExprKind::Bool(b), MirType::Bool, MirType::Int(_)) => Some(MirExprKind::Int(i128::from(*b))),
        (MirExprKind::Float(f), MirType::Float32, MirType::Float64) => Some(MirExprKind::Float(*f)),
        (MirExprKind::Float(f), MirType::Float64, MirType::Float32) => Some(MirExprKind::Float(round_f32(*f))),
        _ => None,
    }
}

const fn bit_mask(w: IntWidth) -> u128 {
    u128::MAX >> (128 - w.bit_width())
}

/// Two's-complement bit pattern of an in-range `n` in the low `w.bit_width()` bits.
#[allow(clippy::cast_sign_loss)]
const fn to_bits(n: i128, w: IntWidth) -> u128 {
    (n as u128) & bit_mask(w)
}

/// Value of the low `w.bit_width()` bits of `bits` as a `w` integer.
#[allow(clippy::cast_possible_wrap)]
const fn from_bits(bits: u128, w: IntWidth) -> i128 {
    let b = bits & bit_mask(w);
    if w.bit_width() < 128 && w.is_signed() && b >> (w.bit_width() - 1) == 1 { b as i128 - (1i128 << w.bit_width()) } else { b as i128 }
}

/// Shift / rotate count when it is inside `0..bit_width` (otherwise the runtime trap stays).
fn bit_count(count: i128, w: IntWidth) -> Option<u32> {
    u32::try_from(count).ok().filter(|n| *n < w.bit_width())
}

/// Constant integer operands `(a, b, value width)` when both are in range of their types.
fn int_pair(l: &MirExpr, r: &MirExpr) -> Option<(i128, i128, IntWidth)> {
    match (&l.kind, &r.kind, &l.ty, &r.ty) {
        (MirExprKind::Int(a), MirExprKind::Int(b), MirType::Int(w), MirType::Int(cw)) if w.in_range(*a) && cw.in_range(*b) => Some((*a, *b, *w)),
        _ => None,
    }
}

// @sace-calls int_pair
// @sace-calls bit_count
fn fold_bitwise(op: BinOp, l: &MirExpr, r: &MirExpr) -> Option<MirExprKind> {
    let (a, b, w) = int_pair(l, r)?;
    let bits = to_bits(a, w);
    let value = match op {
        BinOp::BitAnd => bits & to_bits(b, w),
        BinOp::BitOr => bits | to_bits(b, w),
        BinOp::BitXor => bits ^ to_bits(b, w),
        BinOp::Shl => bits << bit_count(b, w)?,
        BinOp::Shr if w.is_signed() => return Some(MirExprKind::Int(a >> bit_count(b, w)?)),
        BinOp::Shr => bits >> bit_count(b, w)?,
        _ => return None,
    };
    Some(MirExprKind::Int(from_bits(value, w)))
}

// @sace-calls int_pair
// @sace-calls bit_count
fn fold_rotate(left: bool, value: &MirExpr, count: &MirExpr) -> Option<MirExprKind> {
    let (a, b, w) = int_pair(value, count)?;
    let (bits, n, width) = (to_bits(a, w), bit_count(b, w)?, w.bit_width());
    let rotated = match (n, left) {
        (0, _) => bits,
        (_, true) => (bits << n) | (bits >> (width - n)),
        (_, false) => (bits >> n) | (bits << (width - n)),
    };
    Some(MirExprKind::Int(from_bits(rotated, w)))
}

/// Count only the bits of the constant's declared width.
fn fold_popcount(kind: crate::mir::BitCount, value: &MirExpr) -> Option<MirExprKind> {
    let (MirExprKind::Int(a), MirType::Int(w)) = (&value.kind, &value.ty) else { return None };
    w.in_range(*a).then(|| {
        use crate::mir::BitCount;
        let u = to_bits(*a, *w);
        let n = match kind {
            BitCount::Ones => u.count_ones(),
            BitCount::Leading => u.leading_zeros() - (128 - w.bit_width()),
            BitCount::Trailing => u.trailing_zeros().min(w.bit_width()),
        };
        MirExprKind::Int(i128::from(n))
    })
}

// @sace-calls fold_constants
// @sace-calls verify_mir
/// Run all `SAL-MIR` optimization passes on `module` and verify the resulting IR.
///
/// # Errors
/// Returns [`MirError::Verify`] if post-optimization verification fails.
pub fn optimize_mir(module: &mut MirModule) -> Result<(), MirError> {
    for func in &mut module.functions {
        fold_constants(&mut func.body);
    }
    verify_mir(module)
}

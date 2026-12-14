//! Sound condition refinement of integer ranges on branch edges.
//!
//! On an edge where a comparison `x op e` (or `e op x`) is known to hold (the `then` arm of an
//! `If`, a `while` body, the right operand of `and`) or to fail (the `else` arm, the right
//! operand of `or`, the fall-through of a `TrapIf`), the interval of a tracked local `x` is
//! intersected with the values that satisfy the comparison for some value in the range of `e`.
//!
//! Only non-escaped integer locals are refined, so the compared value is the local's current
//! value: evaluating a condition never writes such a local (inside an expression only `edit`
//! arguments write locals, and those locals are never tracked). `a and b` holds only when both
//! hold, `a or b` fails only when both fail, and `not a` flips the edge. Comparisons are on
//! mathematical values (`icmp` is signed / unsigned by the operand type), exactly the values an
//! [`IntRange`] describes. An empty intersection (a dead edge) keeps the previous fact, which
//! stays sound.

use super::range::{IntRange, RangeCx, RangeEnv};
use sal_core::ast::{BinOp, UnaryOp};
use sal_mir::mir::{MirExpr, MirExprKind, MirPattern, MirStmt, MirType};
use std::collections::BTreeSet;
use sal_core::numeric::wide::WideInt;

/// `op` with its operands swapped (`a < b` iff `b > a`).
const fn refine_flip(op: BinOp) -> Option<BinOp> {
    Some(match op {
        BinOp::Lt => BinOp::Gt,
        BinOp::Le => BinOp::Ge,
        BinOp::Gt => BinOp::Lt,
        BinOp::Ge => BinOp::Le,
        BinOp::Eq => BinOp::Eq,
        BinOp::Ne => BinOp::Ne,
        _ => return None,
    })
}

/// The comparison that holds exactly when `op` fails.
const fn refine_negate(op: BinOp) -> Option<BinOp> {
    Some(match op {
        BinOp::Lt => BinOp::Ge,
        BinOp::Le => BinOp::Gt,
        BinOp::Gt => BinOp::Le,
        BinOp::Ge => BinOp::Lt,
        BinOp::Eq => BinOp::Ne,
        BinOp::Ne => BinOp::Eq,
        _ => return None,
    })
}

/// The values of `x` that satisfy `x op v` for some `v` in `r` (`None`: no usable fact).
pub(super) fn refine_interval(op: BinOp, x: IntRange, r: IntRange) -> Option<IntRange> {
    let (lo, hi) = match op {
        BinOp::Lt => (x.lo, x.hi.min(r.hi.checked_sub(WideInt::ONE)?)),
        BinOp::Le => (x.lo, x.hi.min(r.hi)),
        BinOp::Gt => (x.lo.max(r.lo.checked_add(WideInt::ONE)?), x.hi),
        BinOp::Ge => (x.lo.max(r.lo), x.hi),
        BinOp::Eq => (x.lo.max(r.lo), x.hi.min(r.hi)),
        BinOp::Ne if r.lo == r.hi && x.lo == r.lo => (x.lo.checked_add(WideInt::ONE)?, x.hi),
        BinOp::Ne if r.lo == r.hi && x.hi == r.hi => (x.lo, x.hi.checked_sub(WideInt::ONE)?),
        _ => return None,
    };
    (lo <= hi).then_some(IntRange { lo, hi })
}

impl RangeCx<'_> {
    // @sace-calls refine_local_cmp
    // @sace-calls refine_negate
    // @sace-calls refine_flip
    /// Refine `env` on the edge where `cond` evaluated to `truth`.
    pub(super) fn refine_on_edge(&self, cond: &MirExpr, truth: bool, env: &mut RangeEnv) {
        match &cond.kind {
            MirExprKind::Unary { op: UnaryOp::Not, operand } => self.refine_on_edge(operand, !truth, env),
            MirExprKind::Binary { op: BinOp::And, lhs, rhs } if truth => {
                self.refine_on_edge(lhs, true, env);
                self.refine_on_edge(rhs, true, env);
            }
            MirExprKind::Binary { op: BinOp::Or, lhs, rhs } if !truth => {
                self.refine_on_edge(lhs, false, env);
                self.refine_on_edge(rhs, false, env);
            }
            MirExprKind::Binary { op, lhs, rhs } => {
                let Some(holds) = (if truth { refine_flip(*op).map(|_| *op) } else { refine_negate(*op) }) else {
                    return;
                };
                self.refine_local_cmp(holds, lhs, rhs, env);
                if let Some(flipped) = refine_flip(holds) {
                    self.refine_local_cmp(flipped, rhs, lhs, env);
                }
            }
            _ => {}
        }
    }

    // @sace-calls is_escaped
    // @sace-calls eval
    // @sace-calls full
    // @sace-calls refine_interval
    /// Narrow local `x` (if tracked) to the values satisfying `x op other`.
    fn refine_local_cmp(&self, op: BinOp, x: &MirExpr, other: &MirExpr, env: &mut RangeEnv) {
        let (name, w, shift) = match (&x.kind, &x.ty) {
            (MirExprKind::Local(n), MirType::Int(w)) => (n, *w, WideInt::ZERO),
            (MirExprKind::Binary { op: BinOp::Add, lhs, rhs }, MirType::Int(w)) => match (&lhs.kind, &rhs.kind) {
                (MirExprKind::Local(n), MirExprKind::Int(k)) | (MirExprKind::Int(k), MirExprKind::Local(n)) => (n, *w, WideInt::from(*k)),
                _ => return,
            },
            (MirExprKind::Binary { op: BinOp::Sub, lhs, rhs }, MirType::Int(w)) => match (&lhs.kind, &rhs.kind) {
                (MirExprKind::Local(n), MirExprKind::Int(k)) => match WideInt::from(*k).checked_neg() {
                    Some(s) => (n, *w, s),
                    None => return,
                },
                _ => return,
            },
            _ => return,
        };
        if self.is_escaped(name) || other.ty != x.ty {
            return;
        }
        let Some(r) = self.eval(other, env) else { return };
        let (Some(lo), Some(hi)) = (r.lo.checked_sub(shift), r.hi.checked_sub(shift)) else { return };
        let cur = env.get(name).copied().map_or(IntRange::full(w), |c| c.clamp(w));
        if let Some(next) = refine_interval(op, cur, IntRange { lo, hi }) {
            env.insert(name.clone(), next);
        }
    }
}

/// If `prev` is `let b = expr` (`Bool`) and `cond` is `b` or `!b`, return `(expr, flipped)`
/// so `refine_on_edge` sees the underlying comparison (e.g. annotated `while` exit guards).
pub(super) fn inline_bool_cond<'m>(prev: Option<&'m MirStmt>, cond: &'m MirExpr) -> (&'m MirExpr, bool) {
    let Some(MirStmt::Let { name, ty: MirType::Bool, value }) = prev else { return (cond, false) };
    match &cond.kind {
        MirExprKind::Local(n) if n == name => (value, false),
        MirExprKind::Unary { op: UnaryOp::Not, operand } if matches!(&operand.kind, MirExprKind::Local(n) if n == name) => (value, true),
        _ => (cond, false),
    }
}

/// Every local declared anywhere in `stmts`: `let` names, `for` variables, and `match` bindings.
pub(super) fn refine_decls(stmts: &[MirStmt], out: &mut BTreeSet<String>) {
    for stmt in stmts {
        match stmt {
            MirStmt::Let { name, .. } => {
                out.insert(name.clone());
            }
            MirStmt::ForRange { var, body, .. } => {
                out.insert(var.clone());
                refine_decls(body, out);
            }
            MirStmt::While { body, .. } => refine_decls(body, out),
            MirStmt::If { then_body, else_body, .. } => {
                refine_decls(then_body, out);
                refine_decls(else_body, out);
            }
            MirStmt::Match { arms, .. } => {
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        out.extend(bindings.iter().map(|b| b.local.clone()));
                    }
                    refine_decls(&arm.body, out);
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod refine_tests {
    use super::{BinOp, IntRange, WideInt, refine_interval};
    use super::super::range::binop_range;

    #[test]
    fn unsigned_128_endpoints_do_not_wrap() {
        let max = WideInt::from(u128::MAX);
        let full = IntRange { lo: WideInt::ZERO, hi: max };
        let top = IntRange::exact(max);
        let one = IntRange::exact(1);
        assert_eq!(refine_interval(BinOp::Lt, full, top), Some(IntRange { hi: max - 1, ..full }));
        assert_eq!(binop_range(BinOp::Add, top, one), Some(IntRange::exact(max + 1)));
        assert_eq!(binop_range(BinOp::BitXor, full, full), Some(full));
        assert_eq!(binop_range(BinOp::Shr, top, IntRange::exact(127)), Some(one));
        assert_eq!(binop_range(BinOp::Mul, full, full), None);
    }

    fn r(lo: i128, hi: i128) -> IntRange {
        IntRange { lo: lo.into(), hi: hi.into() }
    }

    #[test]
    fn refine_interval_narrows_soundly() {
        let u16_full = r(0, 65_535);
        assert_eq!(refine_interval(BinOp::Lt, u16_full, r(16, 16)), Some(r(0, 15)));
        assert_eq!(refine_interval(BinOp::Le, u16_full, r(0, 15)), Some(r(0, 15)));
        assert_eq!(refine_interval(BinOp::Gt, r(-5, 5), r(0, 9)), Some(r(1, 5)));
        assert_eq!(refine_interval(BinOp::Ge, r(-5, 5), r(2, 3)), Some(r(2, 5)));
        assert_eq!(refine_interval(BinOp::Eq, r(0, 100), r(7, 7)), Some(r(7, 7)));
        assert_eq!(refine_interval(BinOp::Ne, r(0, 100), r(0, 0)), Some(r(1, 100)));
        assert_eq!(refine_interval(BinOp::Ne, r(0, 100), r(100, 100)), Some(r(0, 99)));
        // `x != 50` and `x < unknown` say nothing new about an interval.
        assert_eq!(refine_interval(BinOp::Ne, r(0, 100), r(50, 50)), None);
        assert_eq!(refine_interval(BinOp::Lt, r(0, 10), r(0, 1_000)), Some(r(0, 10)));
        // A dead edge (`x < 0` on `x >= 0`) yields no fact rather than an empty interval.
        assert_eq!(refine_interval(BinOp::Lt, r(0, 10), r(0, 0)), None);
        assert_eq!(refine_interval(BinOp::Add, r(0, 10), r(0, 0)), None);
    }
}

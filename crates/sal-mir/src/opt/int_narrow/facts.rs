//! Flow-insensitive, bounded-depth range facts for every narrowing key.
//!
//! The range of a key is the hull of every value written to it, solved by Kleene iteration
//! from "never written" with Gauss-Seidel updates. A key that grows again after
//! [`WIDEN_FROM`] rounds jumps to its full type (so a self-feeding accumulator such as
//! `s = s + i` is never narrowed), and a run still changing after [`MAX_ROUNDS`] gives up on
//! the whole module: no global fixed point is ever chased (see the Fast-Path Firewall).
//!
//! A by-value parameter that is never reassigned nor shadowed takes the bounds the function's
//! leading `requires` checks establish (`TrapIf` with `TRAP_CONTRACT` at the very top of the
//! body, past `$` snapshot temporaries): every statement after them runs only when they held.
//! The prefix itself runs *before* a later `requires` held, so it is never rewritten, a key it
//! writes is never tracked, and a record it mentions is never narrowed ([`requires_prefix`]).

use super::decls::{Decls, Key, Src};
use super::iv::{NarrowIv, narrow_binop, narrowable_op};
use crate::mir::{MirExpr, MirExprKind, MirFunction, MirStmt, MirType, TRAP_CONTRACT};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use std::collections::BTreeMap;

/// Rounds after which a key that grows again is widened to its full type.
const WIDEN_FROM: usize = 2;

/// Hard bound on fixed-point rounds.
const MAX_ROUNDS: usize = 8;

/// Solved ranges of every tracked key, plus the parameter bounds they were derived from.
#[derive(Debug, Default)]
pub(super) struct Facts {
    pub widths: BTreeMap<Key, IntWidth>,
    vals: BTreeMap<Key, Option<NarrowIv>>,
    /// Entry bounds of by-value parameters, by function number.
    params: BTreeMap<(usize, String), NarrowIv>,
}

impl Facts {
    /// Solved range of a tracked key.
    pub(super) fn key(&self, k: &Key) -> Option<NarrowIv> {
        self.vals.get(k).copied().flatten()
    }

    // @sace-calls of_width
    // @sace-calls exact
    // @sace-calls clamp
    // @sace-calls narrow_binop
    // @sace-calls narrowable_op
    /// Range of integer expression `e` of function number `fi` (`None`: it reads a key with no
    /// value yet, or `e` is no integer).
    pub(super) fn eval(&self, fi: usize, e: &MirExpr) -> Option<NarrowIv> {
        let MirType::Int(w) = e.ty else { return None };
        let full = NarrowIv::of_width(w);
        let iv = match &e.kind {
            MirExprKind::Int(v) => NarrowIv::exact(WideInt::from(*v)),
            MirExprKind::Zero => NarrowIv::exact(WideInt::ZERO),
            MirExprKind::Local(x) => {
                let k = Key::Local(fi, x.clone());
                if self.widths.contains_key(&k) {
                    self.vals.get(&k).copied().flatten()?
                } else {
                    self.params.get(&(fi, x.clone())).copied().unwrap_or(full)
                }
            }
            MirExprKind::Field { base, field } => match &base.ty {
                MirType::Record(r) if self.widths.contains_key(&Key::Field(r.clone(), field.clone())) => self.vals.get(&Key::Field(r.clone(), field.clone())).copied().flatten()?,
                _ => full,
            },
            MirExprKind::Binary { op, lhs, rhs } if narrowable_op(*op) => {
                let (l, r) = (self.eval(fi, lhs)?, self.eval(fi, rhs)?);
                narrow_binop(*op, l, r).unwrap_or(full)
            }
            MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
                let v = self.eval(fi, operand)?;
                v.hi.checked_neg().zip(v.lo.checked_neg()).map_or(full, |(lo, hi)| NarrowIv { lo, hi })
            }
            MirExprKind::Cast(inner) if matches!(inner.ty, MirType::Int(_)) => self.eval(fi, inner)?,
            MirExprKind::BitCount(..) => NarrowIv { lo: WideInt::ZERO, hi: WideInt::from(128) },
            _ => full,
        };
        Some(iv.clamp(w))
    }

    // @sace-calls below_or_at
    // @sace-calls exact
    /// Range a write contributes (`None`: not yet known).
    fn eval_src(&self, src: Src<'_>) -> Option<NarrowIv> {
        match src {
            Src::Expr(fi, e) => self.eval(fi, e),
            Src::Range(fi, start, end, head) => {
                let (s, e) = (self.eval(fi, start)?, self.eval(fi, end)?);
                if head {
                    // The head reads `i == start` (even on an empty range) and `i == end` on exit.
                    return Some(NarrowIv { lo: s.lo, hi: s.hi.max(e.hi) });
                }
                // The body reads `start <= i < end`; an always-empty range keeps only `start`.
                Some(s.below_or_at(e.hi - 1).map_or(s, |v| NarrowIv { lo: v.lo, hi: e.hi - 1 }))
            }
        }
    }

    // @sace-calls clamp
    // @sace-calls join
    // @sace-calls of_width
    // @sace-calls eval_src
    /// One Kleene round; `true` when some key changed.
    fn round(&mut self, writes: &[(Key, Src<'_>)], widen: bool) -> bool {
        let mut changed = false;
        for (k, src) in writes {
            let (Some(v), Some(w)) = (self.eval_src(*src), self.widths.get(k).copied()) else { continue };
            let v = v.clamp(w);
            let cur = self.vals.get(k).copied().flatten();
            let next = cur.map_or(v, |c| c.join(v));
            if cur != Some(next) {
                let next = if widen && cur.is_some() { NarrowIv::of_width(w) } else { next };
                self.vals.insert(k.clone(), Some(next));
                changed = true;
            }
        }
        changed
    }
}

/// Bound a `requires` comparison `Local(p) op k` (or `k op Local(p)`) puts on `p`.
fn compare_bound(op: BinOp, lhs: &MirExpr, rhs: &MirExpr) -> Option<(String, Option<WideInt>, Option<WideInt>)> {
    let (name, k, op) = match (&lhs.kind, &rhs.kind) {
        (MirExprKind::Local(p), MirExprKind::Int(k)) => (p, WideInt::from(*k), op),
        (MirExprKind::Int(k), MirExprKind::Local(p)) => (p, WideInt::from(*k), match op {
            BinOp::Lt => BinOp::Gt,
            BinOp::Le => BinOp::Ge,
            BinOp::Gt => BinOp::Lt,
            BinOp::Ge => BinOp::Le,
            other => other,
        }),
        _ => return None,
    };
    let one = WideInt::ONE;
    let (lo, hi) = match op {
        BinOp::Ge => (Some(k), None),
        BinOp::Gt => (Some(k + one), None),
        BinOp::Le => (None, Some(k)),
        BinOp::Lt => (None, Some(k - one)),
        BinOp::Eq => (Some(k), Some(k)),
        _ => return None,
    };
    Some((name.clone(), lo, hi))
}

// @sace-calls above_or_at
// @sace-calls below_or_at
// @sace-calls compare_bound
/// Every bound conjunction `c` establishes, applied to `out`.
fn conj_bounds(c: &MirExpr, out: &mut BTreeMap<String, NarrowIv>) {
    let MirExprKind::Binary { op, lhs, rhs } = &c.kind else { return };
    if *op == BinOp::And {
        conj_bounds(lhs, out);
        conj_bounds(rhs, out);
        return;
    }
    let Some((p, lo, hi)) = compare_bound(*op, lhs, rhs) else { return };
    let Some(cur) = out.get(&p).copied() else { return };
    let cur = lo.map_or(Some(cur), |b| cur.above_or_at(b));
    let cur = cur.and_then(|c| hi.map_or(Some(c), |b| c.below_or_at(b)));
    if let Some(v) = cur {
        out.insert(p, v);
    }
}

/// Length of the leading `requires` prefix of `body`: `TRAP_CONTRACT` checks and `$` snapshot
/// temporaries. The parameter bounds hold only *after* it, so narrowing never rewrites it, never
/// narrows a key it writes and never narrows a record it mentions.
pub(super) fn requires_prefix(body: &[MirStmt]) -> usize {
    body.iter()
        .take_while(|s| match s {
            MirStmt::TrapIf { code, .. } => *code == TRAP_CONTRACT,
            MirStmt::Let { name, .. } => name.starts_with('$'),
            _ => false,
        })
        .count()
}

// @sace-calls of_type
// @sace-calls conj_bounds
// @sace-calls requires_prefix
/// Entry bounds the leading `requires` checks of `f` put on its never-reassigned by-value
/// integer parameters (valid past [`requires_prefix`] only).
fn param_bounds(f: &MirFunction, assigned: &dyn Fn(&str) -> bool) -> BTreeMap<String, NarrowIv> {
    let mut out: BTreeMap<String, NarrowIv> = f.params.iter().filter(|p| p.mode != sal_core::ast::ParamMode::Edit && !assigned(&p.name)).filter_map(|p| Some((p.name.clone(), NarrowIv::of_type(&p.ty)?))).collect();
    for stmt in f.body.iter().take(requires_prefix(&f.body)) {
        if let MirStmt::TrapIf { cond, .. } = stmt
            && let MirExprKind::Unary { op: UnaryOp::Not, operand } = &cond.kind
        {
            conj_bounds(operand, &mut out);
        }
    }
    out
}

// @sace-calls exact
// @sace-calls of_width
// @sace-calls param_bounds
// @sace-calls round
/// Solves the range of every key of `d` (`None`: no fixed point within [`MAX_ROUNDS`]).
pub(super) fn solve(fns: &[MirFunction], d: &Decls<'_>) -> Option<Facts> {
    let mut facts = Facts { widths: d.widths.clone(), ..Facts::default() };
    for (fi, f) in fns.iter().enumerate() {
        let assigned = |p: &str| d.assigned.contains(&Key::Local(fi, p.to_string()));
        for (p, iv) in param_bounds(f, &assigned) {
            facts.params.insert((fi, p), iv);
        }
    }
    for k in d.widths.keys() {
        let zero = matches!(k, Key::Field(..)).then(|| NarrowIv::exact(WideInt::ZERO));
        facts.vals.insert(k.clone(), zero);
    }
    let converged = (0..MAX_ROUNDS).any(|r| !facts.round(&d.writes, r >= WIDEN_FROM));
    if !converged {
        return None;
    }
    // A write that still reads a never-written key (a closed cycle of unknowns) widens its key.
    let stuck: Vec<Key> = d.writes.iter().filter(|(_, s)| facts.eval_src(*s).is_none()).map(|(k, _)| k.clone()).collect();
    if stuck.is_empty() {
        return Some(facts);
    }
    for k in stuck {
        let full = facts.widths.get(&k).map(|w| NarrowIv::of_width(*w));
        facts.vals.insert(k, full);
    }
    let converged = (0..MAX_ROUNDS).any(|r| !facts.round(&d.writes, r >= WIDEN_FROM));
    (converged && d.writes.iter().all(|(_, s)| facts.eval_src(*s).is_some())).then_some(facts)
}

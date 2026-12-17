//! Which keys narrow, and to which width.
//!
//! A value is *shapeable* into a narrower width `n` when it can be computed in `n` with exactly
//! the traps it had: every node's exact range fits `n` (so no re-typed operator overflows where
//! the wide one did not), its leaves are literals, keys or locals whose range fits `n` (a leaf of
//! another width is converted, and a narrowing conversion of a fitting value never traps), and
//! its operators are `+ - * / %` (division only where [`super::iv::narrow_binop`] models it) and
//! negation. A key narrows to the smallest allowed width its range fits such that every write to
//! it is shapeable into that width's [`compute_width`]; otherwise it keeps its 64-bit type.
//!
//! *Free* shaping (comparisons, array indices) also forbids any narrowing conversion, so it only
//! ever re-types nodes and widens leaves: it never adds a check.

use super::decls::{Decls, Key, Src};
use super::facts::Facts;
use super::iv::{NarrowIv, narrow_binop, narrowable_op, narrower};
use crate::mir::{MirExpr, MirExprKind, MirType};
use sal_core::ast::UnaryOp;
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Chosen width of every narrowed key.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(super) struct Plan {
    pub keys: BTreeMap<Key, IntWidth>,
}

impl Plan {
    /// Narrowed width of local `name` of function number `fi`.
    pub(super) fn local(&self, fi: usize, name: &str) -> Option<IntWidth> {
        self.keys.get(&Key::Local(fi, name.to_string())).copied()
    }

    /// Narrowed width of field `field` of record type `ty`.
    pub(super) fn field(&self, ty: &MirType, field: &str) -> Option<IntWidth> {
        let MirType::Record(r) = ty else { return None };
        self.keys.get(&Key::Field(r.clone(), field.to_string())).copied()
    }

    // @sace-calls local
    // @sace-calls field
    /// The width a leaf reads as: its narrowed width, else its own type.
    fn leaf_width(&self, fi: usize, e: &MirExpr) -> Option<IntWidth> {
        let own = match e.ty {
            MirType::Int(w) => Some(w),
            _ => None,
        };
        match &e.kind {
            MirExprKind::Local(x) => self.local(fi, x).or(own),
            MirExprKind::Field { base, field } => self.field(&base.ty, field).or(own),
            _ => own,
        }
    }
}

/// Width a value stored into a key of width `n` is computed in: `n`, but never below 32 bits
/// (every target computes natively in 32 bits; an 8 / 16-bit key is stored through one proved
/// narrowing conversion instead of being computed with narrow overflow checks).
pub(super) const fn compute_width(n: IntWidth) -> IntWidth {
    match n {
        IntWidth::Int8 | IntWidth::Int16 => IntWidth::Int32,
        IntWidth::UInt8 | IntWidth::UInt16 => IntWidth::UInt32,
        other => other,
    }
}

/// `true` when converting a `from` value to `to` can never trap.
pub(super) const fn widens(from: IntWidth, to: IntWidth) -> bool {
    from.is_signed() == to.is_signed() && from.bit_width() <= to.bit_width()
}

/// Shaping context: the facts, and (free shaping) the plan leaves are read under.
pub(super) struct Shaper<'a> {
    pub facts: &'a Facts,
    pub free: Option<&'a Plan>,
}

impl Shaper<'_> {
    // @sace-calls eval
    // @sace-calls narrow_binop
    // @sace-calls narrowable_op
    // @sace-calls leaf_width
    // @sace-calls widens
    /// `true` when `e` (of function number `fi`) is shapeable into `n`.
    pub(super) fn fits(&self, fi: usize, e: &MirExpr, n: IntWidth) -> bool {
        if !matches!(e.ty, MirType::Int(w) if w.is_signed() == n.is_signed()) || !self.facts.eval(fi, e).is_some_and(|v| v.fits(n)) {
            return false;
        }
        match &e.kind {
            MirExprKind::Int(_) | MirExprKind::Zero => true,
            MirExprKind::Local(_) | MirExprKind::Field { .. } => {
                self.free.is_none_or(|plan| plan.leaf_width(fi, e).is_some_and(|w| widens(w, n)))
            }
            MirExprKind::Binary { op, lhs, rhs } if narrowable_op(*op) => {
                let exact = self.facts.eval(fi, lhs).zip(self.facts.eval(fi, rhs)).and_then(|(l, r)| narrow_binop(*op, l, r));
                exact.is_some_and(|v| v.fits(n)) && self.fits(fi, lhs, n) && self.fits(fi, rhs, n)
            }
            MirExprKind::Unary { op: UnaryOp::Neg, operand } => {
                let v = self.facts.eval(fi, operand);
                v.and_then(|v| Some(NarrowIv { lo: v.hi.checked_neg()?, hi: v.lo.checked_neg()? })).is_some_and(|v| v.fits(n)) && self.fits(fi, operand, n)
            }
            MirExprKind::Cast(inner) => match inner.ty {
                MirType::Int(from) => self.free.is_none_or(|_| widens(from, n)),
                _ => false,
            },
            _ => false,
        }
    }

    // @sace-calls local
    // @sace-calls field
    /// `true` when `e` reads some narrowed key (free shaping then saves a widening).
    pub(super) fn reads_narrowed(&self, fi: usize, e: &MirExpr) -> bool {
        let Some(plan) = self.free else { return false };
        match &e.kind {
            MirExprKind::Local(x) => plan.local(fi, x).is_some(),
            MirExprKind::Field { base, field } => plan.field(&base.ty, field).is_some(),
            MirExprKind::Binary { lhs, rhs, .. } => self.reads_narrowed(fi, lhs) || self.reads_narrowed(fi, rhs),
            MirExprKind::Unary { operand, .. } => self.reads_narrowed(fi, operand),
            _ => false,
        }
    }
}

/// Smallest width per key class that narrowing may pick.
#[derive(Debug, Clone, Copy)]
pub(super) struct MinBits {
    pub local: u32,
    pub field: u32,
}

// @sace-calls key
// @sace-calls fits
// @sace-calls narrower
/// The width of every key that narrows.
pub(super) fn choose(d: &Decls<'_>, facts: &Facts, min: MinBits) -> Plan {
    let shaper = Shaper { facts, free: None };
    let mut writes: BTreeMap<&Key, Vec<Src<'_>>> = BTreeMap::new();
    for (k, s) in &d.writes {
        writes.entry(k).or_default().push(*s);
    }
    let mut plan = Plan::default();
    for (k, w) in d.widths.iter().filter(|(k, _)| !d.frozen.contains(*k)) {
        let Some(iv) = facts.key(k) else { continue };
        let bits = if matches!(k, Key::Local(..)) { min.local } else { min.field };
        let srcs = writes.get(k).map(Vec::as_slice).unwrap_or_default();
        let ok = |n: IntWidth| {
            let c = compute_width(n);
            iv.fits(n)
                && srcs.iter().all(|s| match *s {
                    Src::Expr(fi, e) => shaper.fits(fi, e, c),
                    Src::Range(fi, a, b, _) =>shaper.fits(fi, a, n) && shaper.fits(fi, b, n),
                })
        };
        if let Some(n) = narrower(*w, bits).into_iter().find(|n| ok(*n)) {
            plan.keys.insert(k.clone(), n);
        }
    }
    plan
}

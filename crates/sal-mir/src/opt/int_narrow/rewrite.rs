//! Applies a [`Plan`] to `SAL-MIR` while keeping certified proof nodes exact.
//!
//! [`crate::elide::ProvedNodes`] key certified checks by node *address*, so this rewrite never
//! rebuilds or drops a node: it re-types nodes in place (`ty` of a literal, a local or field read,
//! `+ - * / %`, negation, a conversion, a `let`, an `assign` place, a `for` loop) and wraps nodes in
//! a conversion. Wrapping moves exactly one node into a fresh box; every move is recorded
//! ([`Rewriter::moved`]) so a backend carries that node's certified facts to its new address.
//! Every check the narrowing itself proves is recorded too ([`Rewriter::proved`]): a narrowing
//! wrapper's operand provably fits, and a re-typed `+ - * / %` or negation provably neither
//! overflows its new width nor divides by zero (its exact range fits, see [`super::shape`]).
//!
//! A narrowed read where its old 64-bit type is expected is widened back with a conversion that
//! never traps, so every comparison, call argument, return, runtime word and `match` scrutinee
//! sees exactly the value it saw before; comparisons and array indices whose operands all read
//! narrowed keys are shaped *freely* instead (see [`super::shape`]). A value stored into an 8 or
//! 16-bit key is computed in 32 bits and stored through one proved narrowing conversion.

use super::decls::{LocalTypes, place_field};
use super::iv::comparison_op;
use super::shape::{Plan, Shaper, compute_width, widens};
use crate::mir::refs::expr_children_mut;
use crate::mir::{MirExpr, MirExprKind, MirStmt, MirType, SiteKind, SiteNode};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Rewrite state of one function body.
pub(super) struct Rewriter<'a> {
    pub fi: usize,
    pub plan: &'a Plan,
    pub shaper: Shaper<'a>,
    pub types: &'a LocalTypes,
    pub rec_fields: &'a BTreeMap<String, BTreeMap<String, MirType>>,
    /// `(old, new)` address of every non-leaf node a wrapper moved.
    pub moved: Vec<(SiteNode, SiteNode)>,
    /// Every check the narrowing proves impossible: narrowing wrappers and re-typed operators.
    pub proved: Vec<(SiteNode, SiteKind)>,
}

fn node(e: &MirExpr) -> SiteNode {
    SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }
}

impl Rewriter<'_> {
    // @sace-calls node
    // @sace-calls widens
    /// Wraps `e` in a conversion to `to`, recording the move and (narrowing) the proof.
    fn wrap(&mut self, e: &mut MirExpr, to: MirType) {
        let slot = node(e);
        let narrows = match (&e.ty, &to) {
            (MirType::Int(from), MirType::Int(into)) => !widens(*from, *into),
            _ => true,
        };
        let inner = std::mem::replace(e, MirExpr::new(to, MirExprKind::Zero));
        let leaf = matches!(inner.kind, MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::Int(_) | MirExprKind::Zero);
        let boxed = Box::new(inner);
        if !leaf {
            let to = node(&boxed);
            self.moved.push((slot, to));
            for p in self.proved.iter_mut().filter(|p| p.0 == slot) {
                p.0 = to;
            }
        }
        e.kind = MirExprKind::Cast(boxed);
        if narrows {
            self.proved.push((slot, SiteKind::CastOverflow));
        }
    }

    /// Records the checks of re-typed operator `e` as proved (its exact range fits its type).
    fn prove_op(&mut self, e: &MirExpr) {
        let kinds: &[SiteKind] = match &e.kind {
            MirExprKind::Binary { op: BinOp::Add, .. } => &[SiteKind::AddOverflow],
            MirExprKind::Binary { op: BinOp::Sub, .. } => &[SiteKind::SubOverflow],
            MirExprKind::Binary { op: BinOp::Mul, .. } => &[SiteKind::MulOverflow],
            MirExprKind::Binary { op: BinOp::Div, .. } => &[SiteKind::DivZero, SiteKind::DivOverflow],
            MirExprKind::Binary { op: BinOp::Rem, .. } => &[SiteKind::RemZero, SiteKind::RemOverflow],
            MirExprKind::Unary { op: UnaryOp::Neg, .. } => &[SiteKind::NegOverflow],
            _ => &[],
        };
        self.proved.extend(kinds.iter().map(|k| (node(e), *k)));
    }

    // @sace-calls field
    /// Narrowed width of the field read `e` (a `Field` node), if any.
    fn field_width(&self, e: &MirExpr) -> Option<IntWidth> {
        match &e.kind {
            MirExprKind::Field { base, field } => self.plan.field(&base.ty, field),
            _ => None,
        }
    }

    // @sace-calls local
    // @sace-calls wrap
    // @sace-calls keep
    // @sace-calls prove_op
    // @sace-calls field_width
    /// Re-types `e` (shapeable into `n`, see [`Shaper::fits`]) to compute in `n`.
    pub(super) fn shape(&mut self, e: &mut MirExpr, n: IntWidth) {
        let ty = MirType::Int(n);
        match &mut e.kind {
            MirExprKind::Int(_) | MirExprKind::Zero => e.ty = ty,
            MirExprKind::Local(x) => {
                if let Some(w) = self.plan.local(self.fi, x) {
                    e.ty = MirType::Int(w);
                }
                if e.ty != ty {
                    self.wrap(e, ty);
                }
            }
            MirExprKind::Field { base, .. } => {
                self.keep(base);
                if let Some(w) = self.field_width(e) {
                    e.ty = MirType::Int(w);
                }
                if e.ty != ty {
                    self.wrap(e, ty);
                }
            }
            MirExprKind::Binary { lhs, rhs, .. } => {
                self.shape(lhs, n);
                self.shape(rhs, n);
                e.ty = ty;
                self.prove_op(e);
            }
            MirExprKind::Unary { operand, .. } => {
                self.shape(operand, n);
                e.ty = ty;
                self.prove_op(e);
            }
            MirExprKind::Cast(inner) => {
                self.keep(inner);
                e.ty = ty;
            }
            _ => {
                self.keep(e);
                self.wrap(e, ty);
            }
        }
    }

    // @sace-calls shape
    // @sace-calls wrap
    // @sace-calls compute_width
    /// Shapes `e` for a store into a key of width `n`: computed in [`compute_width`], then
    /// narrowed once by a proved conversion when that is wider.
    fn store(&mut self, e: &mut MirExpr, n: IntWidth) {
        let literal = matches!(e.kind, MirExprKind::Int(_) | MirExprKind::Zero);
        let c = if literal { n } else { compute_width(n) };
        self.shape(e, c);
        if c != n {
            self.wrap(e, MirType::Int(n));
        }
    }

    // @sace-calls fits
    // @sace-calls reads_narrowed
    /// The 32-bit width `e` shapes into freely (no check added, a widening saved), if any.
    fn free_width(&self, e: &MirExpr, also: Option<&MirExpr>) -> Option<IntWidth> {
        let n = match e.ty {
            MirType::Int(IntWidth::Int64) => IntWidth::Int32,
            MirType::Int(IntWidth::UInt64) => IntWidth::UInt32,
            _ => return None,
        };
        let reads = self.shaper.reads_narrowed(self.fi, e) || also.is_some_and(|o| self.shaper.reads_narrowed(self.fi, o));
        (reads && self.shaper.fits(self.fi, e, n) && also.is_none_or(|o| self.shaper.fits(self.fi, o, n))).then_some(n)
    }

    // @sace-calls comparison_op
    // @sace-calls local
    // @sace-calls wrap
    // @sace-calls shape
    // @sace-calls store
    // @sace-calls free_width
    // @sace-calls field_width
    /// Rewrites `e` in a position that keeps its type.
    pub(super) fn keep(&mut self, e: &mut MirExpr) {
        let orig = e.ty.clone();
        match &mut e.kind {
            MirExprKind::Local(x) => {
                if let Some(w) = self.plan.local(self.fi, x) {
                    e.ty = MirType::Int(w);
                    self.wrap(e, orig);
                }
            }
            MirExprKind::Field { base, .. } => {
                self.keep(base);
                if let Some(w) = self.field_width(e) {
                    e.ty = MirType::Int(w);
                    self.wrap(e, orig);
                }
            }
            MirExprKind::Record { fields, .. } => {
                for (f, v) in fields.iter_mut() {
                    match self.plan.field(&orig, f) {
                        Some(n) => self.store(v, n),
                        None => self.keep(v),
                    }
                }
            }
            MirExprKind::Binary { op, lhs, rhs } if comparison_op(*op) && lhs.ty == rhs.ty => {
                if let Some(n) = self.free_width(lhs, Some(rhs)) {
                    self.shape(lhs, n);
                    self.shape(rhs, n);
                } else {
                    self.keep(lhs);
                    self.keep(rhs);
                }
            }
            MirExprKind::ArrayGet { array, index } => {
                self.keep(array);
                self.index(index);
            }
            _ => {
                for c in expr_children_mut(e) {
                    self.keep(c);
                }
            }
        }
    }

    // @sace-calls free_width
    // @sace-calls shape
    // @sace-calls keep
    /// An array index: an `Int32` index is native, so shape it freely into `Int32` when possible
    /// (an unsigned index keeps its type).
    fn index(&mut self, e: &mut MirExpr) {
        match self.free_width(e, None) {
            Some(n) if n == IntWidth::Int32 => self.shape(e, n),
            _ => self.keep(e),
        }
    }

    // @sace-calls local
    // @sace-calls field
    // @sace-calls place_field
    /// Narrowed width of the integer key an `assign` to `place` writes.
    fn place_width(&self, place: &crate::mir::MirPlace) -> Option<IntWidth> {
        if place.fields.is_empty() {
            return self.plan.local(self.fi, &place.local);
        }
        let (r, f) = place_field(place, self.types, self.rec_fields).ok()??;
        self.plan.field(&MirType::Record(r), &f)
    }

    // @sace-calls local
    // @sace-calls keep
    // @sace-calls shape
    // @sace-calls store
    // @sace-calls index
    // @sace-calls place_width
    /// Rewrites every statement of `body`.
    pub(super) fn stmts(&mut self, body: &mut [MirStmt]) {
        for stmt in body {
            match stmt {
                MirStmt::Let { name, ty, value } => match self.plan.local(self.fi, name) {
                    Some(n) => {
                        *ty = MirType::Int(n);
                        self.store(value, n);
                    }
                    None => self.keep(value),
                },
                MirStmt::Assign { place, value } => match self.place_width(place) {
                    Some(n) => {
                        place.ty = MirType::Int(n);
                        self.store(value, n);
                    }
                    None => self.keep(value),
                },
                MirStmt::ForRange { var, ty, start, end, body } => {
                    if let Some(n) = self.plan.local(self.fi, var) {
                        *ty = MirType::Int(n);
                        self.shape(start, n);
                        self.shape(end, n);
                    } else {
                        self.keep(start);
                        self.keep(end);
                    }
                    self.stmts(body);
                }
                MirStmt::ArraySet { index, value, .. } => {
                    self.index(index);
                    self.keep(value);
                }
                MirStmt::If { cond, then_body, else_body } => {
                    self.keep(cond);
                    self.stmts(then_body);
                    self.stmts(else_body);
                }
                MirStmt::While { cond, body } => {
                    self.keep(cond);
                    self.stmts(body);
                }
                MirStmt::Match { scrutinee, arms } => {
                    self.keep(scrutinee);
                    for a in arms.iter_mut() {
                        self.stmts(&mut a.body);
                    }
                }
                MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => self.keep(e),
                MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
            }
        }
    }
}

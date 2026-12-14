//! Deterministic obligation sites: every place a `SAL-MIR` function can fault gets a stable
//! [`SiteId`], so property tests, `sal emit lean`, `sal prove` and the proof cache all name the
//! same obligation the same way across runs.
//!
//! Numbering is a single walk: statements in source pre-order, and inside each statement the
//! expressions in evaluation order (children left to right, then the node's own sites). A node
//! with two checks numbers them in check order (`DivZero` before `DivOverflow`). Ids depend only
//! on the MIR shape, never on addresses, hashes or timing.
//!
//! [`obligation_sites`] numbers one function body with no contract knowledge. The contract-aware
//! numbering used by `crate::fir` (own `requires` clauses, body with a `Requires` site per callee
//! `requires` clause at each call, then own `ensures` clauses) is built with [`SiteNumbering`].

use super::{
    MirArg, MirExpr, MirExprKind, MirFunction, MirStmt, MirType, TRAP_ASSERT, TRAP_BOUNDS, TRAP_CAST,
    TRAP_CONTRACT, TRAP_DIV_ZERO, ViewOp,
};
use sal_core::ast::{BinOp, UnaryOp};
use sal_core::numeric::IntWidth;
use std::collections::BTreeMap;

/// Stable per-function obligation site number.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteId(pub u32);

/// What can fault at a site.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SiteKind {
    AddOverflow,
    SubOverflow,
    MulOverflow,
    /// `a / b` with `b == 0`.
    DivZero,
    /// Signed `MIN / -1`.
    DivOverflow,
    /// `a % b` with `b == 0`.
    RemZero,
    /// Signed `MIN % -1`.
    RemOverflow,
    /// Signed `-MIN`.
    NegOverflow,
    /// Narrowing integer or float-to-integer cast out of range.
    CastOverflow,
    /// `<<` / `>>` count outside `0..bit_width`.
    ShiftCount,
    /// `rotateLeft` / `rotateRight` count outside `0..bit_width`.
    RotateCount,
    /// Fixed-array index outside `0..len` (read or `arraySet`).
    ArrayBounds,
    /// `Slice` / `StrSlice` index or sub-range out of bounds.
    SliceBounds,
    /// A callee's `requires` clause at a call site.
    Requires,
    /// One of the function's own `ensures` clauses.
    Ensures,
    /// `assert` / `assertEq`.
    Assert,
    /// A checked `sal_rt_*` runtime builtin (container index, `Decimal` arithmetic, ...).
    Runtime,
    /// A `TRAP_CONTRACT` check in *executable* MIR, where `requires` and `ensures` are no longer
    /// distinguishable; contract-free spec MIR (`crate::spec`) never contains one.
    Contract,
}

/// Which part of a function's obligations a site belongs to.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SitePart {
    Body,
    /// Inside the function's own `requires` clause `i` (well-definedness of the clause).
    Requires(u32),
    /// Inside, or (kind [`SiteKind::Ensures`]) the obligation of, own `ensures` clause `i`.
    Ensures(u32),
}

/// One numbered obligation site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObligationSite {
    pub id: SiteId,
    pub kind: SiteKind,
    pub part: SitePart,
    /// For [`SiteKind::Requires`]: the callee and its `requires` clause index.
    pub callee: Option<(String, u32)>,
}

/// Lookup key of a site: MIR node address, kind, and sub-index (callee clause).
pub(crate) type SiteKey = (usize, SiteKind, u32);

/// Address identity of a MIR node during one walk (never part of a [`SiteId`]).
pub(crate) fn site_addr<T>(node: &T) -> usize {
    std::ptr::from_ref(node).addr()
}

/// The MIR node one site is anchored on during one walk: its address, and whether it is a
/// statement (`ArraySet`, `TrapIf`) rather than an expression. The flag keeps a statement and
/// an operand stored at the same address distinct, whatever the enum layout.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteNode {
    pub addr: usize,
    pub stmt: bool,
}

/// Contract-aware site numbering across several MIR bodies of one function.
#[derive(Debug, Default)]
pub(crate) struct SiteNumbering {
    pub sites: Vec<ObligationSite>,
    keys: BTreeMap<SiteKey, SiteId>,
    /// The anchor node of every site, by [`SiteId`].
    nodes: Vec<SiteNode>,
}

impl SiteNumbering {
    fn push(&mut self, key: SiteKey, part: SitePart, callee: Option<(String, u32)>, stmt: bool) -> SiteId {
        let id = SiteId(u32::try_from(self.sites.len()).unwrap_or(u32::MAX));
        self.sites.push(ObligationSite { id, kind: key.1, part, callee });
        self.nodes.push(SiteNode { addr: key.0, stmt });
        self.keys.insert(key, id);
        id
    }

    /// The site previously numbered for `key`.
    pub(crate) fn lookup(&self, key: SiteKey) -> Option<SiteId> {
        self.keys.get(&key).copied()
    }

    // @sace-calls site_walk_stmts
    /// Numbers every site of `f`'s body as `part`; `requires_of(callee)` is the number of
    /// `requires` clauses a callee has (one [`SiteKind::Requires`] site each per call).
    pub(crate) fn walk_fn(&mut self, f: &MirFunction, part: SitePart, requires_of: &dyn Fn(&str) -> u32) {
        let mut w = SiteWalker { out: self, part, requires_of };
        w.site_walk_stmts(&f.body);
    }

    // @sace-calls push
    /// Numbers the obligation of own `ensures` clause `clause`, keyed on `anchor`.
    pub(crate) fn ensures_site(&mut self, anchor: usize, clause: u32) -> SiteId {
        self.push((anchor, SiteKind::Ensures, clause), SitePart::Ensures(clause), None, false)
    }
}

// @sace-calls walk_fn
/// Numbers every obligation site of one function body, without contract knowledge: calls are
/// not sites, and a `TRAP_CONTRACT` check is reported as [`SiteKind::Contract`].
#[must_use]
pub fn obligation_sites(f: &MirFunction) -> Vec<ObligationSite> {
    let mut n = SiteNumbering::default();
    n.walk_fn(f, SitePart::Body, &|_| 0);
    n.sites
}

// @sace-calls walk_fn
/// Every obligation site of `f`'s body paired with the node it is anchored on, in site order,
/// with one [`SiteKind::Requires`] site per clause of each call (`requires_of(callee)` clauses,
/// as the spec numbering counts them). A backend emitting this very `f` (not a copy: addresses
/// are identities of one value) finds the check or call of site `k` at `out[k]`.
#[must_use]
pub fn obligation_site_nodes(f: &MirFunction, requires_of: &dyn Fn(&str) -> u32) -> Vec<(ObligationSite, SiteNode)> {
    let mut n = SiteNumbering::default();
    n.walk_fn(f, SitePart::Body, requires_of);
    n.sites.into_iter().zip(n.nodes).collect()
}

struct SiteWalker<'n, 'r> {
    out: &'n mut SiteNumbering,
    part: SitePart,
    requires_of: &'r dyn Fn(&str) -> u32,
}

impl SiteWalker<'_, '_> {
    // @sace-calls push
    fn site(&mut self, addr: usize, kind: SiteKind, stmt: bool) {
        self.out.push((addr, kind, 0), self.part, None, stmt);
    }

    // @sace-calls site_walk_expr
    // @sace-calls site
    fn site_walk_stmts(&mut self, stmts: &[MirStmt]) {
        for stmt in stmts {
            match stmt {
                MirStmt::Let { value: e, .. } | MirStmt::Assign { value: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => {
                    self.site_walk_expr(e);
                }
                MirStmt::If { cond, then_body, else_body } => {
                    self.site_walk_expr(cond);
                    self.site_walk_stmts(then_body);
                    self.site_walk_stmts(else_body);
                }
                MirStmt::While { cond, body } => {
                    self.site_walk_expr(cond);
                    self.site_walk_stmts(body);
                }
                MirStmt::ForRange { start, end, body, .. } => {
                    self.site_walk_expr(start);
                    self.site_walk_expr(end);
                    self.site_walk_stmts(body);
                }
                MirStmt::ArraySet { place, index, value } => {
                    self.site_walk_expr(index);
                    self.site_walk_expr(value);
                    let kind = if matches!(place.ty, MirType::Slice(_)) { SiteKind::SliceBounds } else { SiteKind::ArrayBounds };
                    self.site(site_addr(stmt), kind, true);
                }
                MirStmt::Match { scrutinee, arms } => {
                    self.site_walk_expr(scrutinee);
                    for arm in arms {
                        self.site_walk_stmts(&arm.body);
                    }
                }
                MirStmt::TrapIf { cond, code } => {
                    self.site_walk_expr(cond);
                    self.site(site_addr(stmt), trap_site_kind(*code), true);
                }
                MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
            }
        }
    }

    // @sace-calls push
    // @sace-calls site_expr_children
    // @sace-calls site_expr_kinds
    // @sace-calls site
    fn site_walk_expr(&mut self, e: &MirExpr) {
        for child in site_expr_children(e) {
            self.site_walk_expr(child);
        }
        for kind in site_expr_kinds(e) {
            self.site(site_addr(e), kind, false);
        }
        if let MirExprKind::Call { callee, .. } = &e.kind {
            for clause in 0..(self.requires_of)(callee) {
                let callee = Some((callee.clone(), clause));
                self.out.push((site_addr(e), SiteKind::Requires, clause), self.part, callee, false);
            }
        }
    }
}

/// The site kind of a `TrapIf` with trap `code`.
const fn trap_site_kind(code: u8) -> SiteKind {
    match code {
        TRAP_ASSERT => SiteKind::Assert,
        TRAP_CONTRACT => SiteKind::Contract,
        TRAP_DIV_ZERO => SiteKind::DivZero,
        TRAP_CAST => SiteKind::CastOverflow,
        TRAP_BOUNDS => SiteKind::ArrayBounds,
        _ => SiteKind::Runtime,
    }
}

/// Sub-expressions of `e` in evaluation order (an `edit` place argument is not evaluated).
pub(crate) fn site_expr_children(e: &MirExpr) -> Vec<&MirExpr> {
    match &e.kind {
        MirExprKind::Field { base: a, .. }
        | MirExprKind::Unary { operand: a, .. }
        | MirExprKind::Cast(a)
        | MirExprKind::BitCount(_, a)
        | MirExprKind::OwnNew(a)
        | MirExprKind::Unbox { boxed: a, .. }
        | MirExprKind::DeepClone(a) => vec![a],
        MirExprKind::Binary { lhs, rhs, .. } => vec![lhs, rhs],
        MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. } | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![a, b],
        MirExprKind::Call { args, .. } => {
            args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).collect()
        }
        MirExprKind::Runtime { args, .. } | MirExprKind::View { args, .. } | MirExprKind::ArrayLit(args) => args.iter().collect(),
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().map(|(_, v)| v).collect(),
        MirExprKind::Int(_)
        | MirExprKind::Float(_)
        | MirExprKind::Bool(_)
        | MirExprKind::Str(_)
        | MirExprKind::DecLit(_)
        | MirExprKind::Zero
        | MirExprKind::Local(_) => Vec::new(),
    }
}

/// `true` if a cast from `from` to `to` can fault (narrowing integer or float-to-integer).
#[must_use]
pub fn cast_can_fault(from: &MirType, to: &MirType) -> bool {
    match (from, to) {
        (MirType::Int(a), MirType::Int(b)) => !IntWidth::can_widen(*a, *b),
        (MirType::Float32 | MirType::Float64, MirType::Int(_)) => true,
        _ => false,
    }
}

/// The sites node `e` itself contributes (after its children), in check order.
pub(crate) fn site_expr_kinds(e: &MirExpr) -> Vec<SiteKind> {
    let signed = |t: &MirType| matches!(t, MirType::Int(w) if w.is_signed());
    let checked = |t: &MirType| matches!(t, MirType::Int(_) | MirType::Decimal);
    match &e.kind {
        MirExprKind::Binary { op, lhs, .. } => match op {
            BinOp::Add if checked(&lhs.ty) => vec![SiteKind::AddOverflow],
            BinOp::Sub if checked(&lhs.ty) => vec![SiteKind::SubOverflow],
            BinOp::Mul if checked(&lhs.ty) => vec![SiteKind::MulOverflow],
            BinOp::Div if checked(&lhs.ty) => {
                if signed(&lhs.ty) { vec![SiteKind::DivZero, SiteKind::DivOverflow] } else { vec![SiteKind::DivZero] }
            }
            BinOp::Rem if checked(&lhs.ty) => {
                if signed(&lhs.ty) { vec![SiteKind::RemZero, SiteKind::RemOverflow] } else { vec![SiteKind::RemZero] }
            }
            BinOp::Shl | BinOp::Shr => vec![SiteKind::ShiftCount],
            _ => Vec::new(),
        },
        MirExprKind::Unary { op: UnaryOp::Neg, operand } if signed(&operand.ty) || operand.ty == MirType::Decimal => {
            vec![SiteKind::NegOverflow]
        }
        MirExprKind::Cast(inner) if cast_can_fault(&inner.ty, &e.ty) => vec![SiteKind::CastOverflow],
        MirExprKind::ArrayGet { .. } => vec![SiteKind::ArrayBounds],
        MirExprKind::Rotate { .. } => vec![SiteKind::RotateCount],
        MirExprKind::View { op: ViewOp::SubSlice | ViewOp::SliceGet | ViewOp::StrSubSlice | ViewOp::StrByteAt, .. } => {
            vec![SiteKind::SliceBounds]
        }
        MirExprKind::Runtime { check_error: true, .. } => vec![SiteKind::Runtime],
        _ => Vec::new(),
    }
}

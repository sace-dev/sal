//! Name unbound fresh values for the scope-exit release pass ([`super`]).
//!
//! A fresh handle (an allocating runtime builtin or a user call returning one) nested inside
//! another expression is never bound to a local, so nothing could release it: `listPush(outer,
//! Holder(xs: listNew()))` left the temporary list at `rc == 1` once `outer` retained its own
//! alias (P1-11), and `stringLength(stringConcat(a, b))` leaked the joined string. Each such value
//! is moved into a fresh `$rel` local declared right before its statement, which the alias
//! groups then release with their block like any other local.
//!
//! Only order-preserving moves are made (Neon B P0-3). An allocation is hoisted only if nothing
//! that writes state was evaluated before it in its statement; a user call (which may write its
//! `edit` places, print or trap) only if nothing but literals and reads of locals it cannot
//! write was. Its own operands move with it. To keep such a call hoistable, every earlier operand
//! of the same expression that the call could observe (a container read, a check that may trap,
//! a local the call edits) is first evaluated into its own `$ev` temporary, in order: `x +
//! listLength(bump(edit x))` reads `x` before `bump` runs. Nothing moves out of the right operand
//! of `and` / `or`, a `while` condition, a view or an `Own` form.

use super::{Names, fresh_result, holds_leaf, releasable_type};
use crate::mir::secret_scrub::type_holds_secret;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirModule, MirStmt};
use sal_core::builtins::lookup_builtin_by_rt;
use sal_core::ast::BinOp;

struct Hoist<'a, 'm> {
    module: &'m MirModule,
    names: &'a mut Names,
    pre: Vec<MirStmt>,
    /// The function binds secrets: no operand is copied into a `$ev` temporary (never scrubbed).
    secret_fn: bool,
    /// Nothing that writes state has been evaluated yet in the current statement.
    pure: bool,
    /// Something other than a literal or a local read (a container read, a check that may trap,
    /// a call) has been evaluated in the current statement.
    opaque: bool,
    /// Locals read so far in the current statement.
    reads: Vec<String>,
}

// @sace-calls hoist_stmt
/// Hoist the unbound fresh values of every statement of `stmts` (recursively).
pub(super) fn hoist_block(module: &MirModule, names: &mut Names, secret_fn: bool, stmts: &mut Vec<MirStmt>) {
    let old = std::mem::take(stmts);
    for stmt in old {
        let mut h = Hoist { module, names: &mut *names, pre: Vec::new(), secret_fn, pure: true, opaque: false, reads: Vec::new() };
        let stmt = h.hoist_stmt(stmt);
        stmts.append(&mut h.pre);
        stmts.extend(stmt);
    }
}

impl Hoist<'_, '_> {
    // @sace-calls hoist_block
    // @sace-calls walk
    // @sace-calls hoist_body
    /// `stmt` with its nested fresh values hoisted into `self.pre` (`None`: the statement itself
    /// became a `$rel` binding).
    fn hoist_stmt(&mut self, stmt: MirStmt) -> Option<MirStmt> {
        Some(match stmt {
            MirStmt::Let { name, ty, mut value } => {
                self.walk(&mut value, false);
                MirStmt::Let { name, ty, value }
            }
            MirStmt::Assign { place, mut value } => {
                self.walk(&mut value, false);
                MirStmt::Assign { place, value }
            }
            MirStmt::ArraySet { place, mut index, mut value } => {
                self.walk(&mut index, true);
                self.walk(&mut value, false);
                MirStmt::ArraySet { place, index, value }
            }
            MirStmt::If { mut cond, mut then_body, mut else_body } => {
                self.walk(&mut cond, true);
                self.hoist_body(&mut then_body);
                self.hoist_body(&mut else_body);
                MirStmt::If { cond, then_body, else_body }
            }
            MirStmt::While { cond, mut body } => {
                self.hoist_body(&mut body);
                MirStmt::While { cond, body }
            }
            MirStmt::ForRange { var, ty, mut start, mut end, mut body } => {
                self.walk(&mut start, true);
                self.walk(&mut end, true);
                self.hoist_body(&mut body);
                MirStmt::ForRange { var, ty, start, end, body }
            }
            MirStmt::Match { mut scrutinee, mut arms } => {
                self.walk(&mut scrutinee, true);
                for arm in &mut arms {
                    self.hoist_body(&mut arm.body);
                }
                MirStmt::Match { scrutinee, arms }
            }
            MirStmt::TrapIf { mut cond, code } => {
                self.walk(&mut cond, true);
                MirStmt::TrapIf { cond, code }
            }
            MirStmt::Return(Some(mut e)) => {
                self.walk(&mut e, false);
                MirStmt::Return(Some(e))
            }
            MirStmt::Expr(mut e) => {
                let was_local = matches!(e.kind, MirExprKind::Local(_));
                self.walk(&mut e, true);
                if !was_local && matches!(e.kind, MirExprKind::Local(_)) {
                    return None;
                }
                MirStmt::Expr(e)
            }
            other => other,
        })
    }

    // @sace-calls hoist_block
    fn hoist_body(&mut self, stmts: &mut Vec<MirStmt>) {
        hoist_block(self.module, self.names, self.secret_fn, stmts);
    }

    // @sace-calls walk_kids
    // @sace-calls eager_kids
    // @sace-calls fresh_candidate
    // @sace-calls may_hoist
    // @sace-calls effectful
    // @sace-calls transparent
    /// Walk `e` in evaluation order, hoisting fresh values (and `e` itself if `hoist`).
    fn walk(&mut self, e: &mut MirExpr, hoist: bool) {
        let (pure, opaque, reads) = (self.pure, self.opaque, self.reads.len());
        let effect = effectful(&e.kind);
        self.walk_kids(eager_kids(e));
        if hoist && fresh_candidate(self.module, e) && self.may_hoist(e, pure, opaque, reads) {
            let call = matches!(e.kind, MirExprKind::Call { .. });
            let name = self.names.fresh("$rel");
            let ty = e.ty.clone();
            let value = std::mem::replace(e, MirExpr::new(ty.clone(), MirExprKind::Local(name.clone())));
            self.pre.push(MirStmt::Let { name, ty, value });
            // The hoisted value (operands included) now precedes the rest of the statement, but an
            // effectful call keeps counting as a write for any later allocation.
            self.pure = pure && !call;
            self.opaque = opaque;
            self.reads.truncate(reads);
            return;
        }
        if effect {
            self.pure = false;
        }
        match &e.kind {
            MirExprKind::Local(n) => self.reads.push(n.clone()),
            k if !transparent(k) => self.opaque = true,
            _ => {}
        }
    }

    // @sace-calls call_scan
    // @sace-calls walk
    // @sace-calls must_spill
    /// Walk operands `kids` in order. Before a later operand holding a hoistable call, each
    /// operand that call could observe is evaluated into a `$ev` temporary, so the call moves
    /// ahead of nothing it could change.
    fn walk_kids(&mut self, mut kids: Vec<&mut MirExpr>) {
        let scans: Vec<(bool, Vec<String>)> = kids.iter_mut().map(|k| {
            let mut places = Vec::new();
            (call_scan(self.module, k, &mut places), places)
        }).collect();
        for (i, kid) in kids.into_iter().enumerate() {
            let (opaque, reads) = (self.opaque, self.reads.len());
            self.walk(kid, true);
            let later = scans.get(i + 1..).unwrap_or_default();
            if !later.iter().any(|(has, _)| *has) {
                continue;
            }
            let written: Vec<&String> = later.iter().flat_map(|(_, p)| p).collect();
            if self.must_spill(kid, &written) {
                let name = self.names.fresh("$ev");
                let ty = kid.ty.clone();
                let value = std::mem::replace(kid, MirExpr::new(ty.clone(), MirExprKind::Local(name.clone())));
                self.pre.push(MirStmt::Let { name, ty, value });
                self.opaque = opaque;
                self.reads.truncate(reads);
            }
        }
    }

    // @sace-calls type_holds_secret
    /// Operand `kid` (already walked) must be evaluated before a later call writing `written`:
    /// anything but a literal or a read of a local the call cannot write, when it can be copied.
    fn must_spill(&self, kid: &MirExpr, written: &[&String]) -> bool {
        let mut root = kid;
        while let MirExprKind::Field { base, .. } = &root.kind {
            root = base.as_ref();
        }
        let observed = match &root.kind {
            MirExprKind::Local(n) => written.contains(&n),
            MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero => false,
            _ => true,
        };
        let ty = &kid.ty;
        observed && !self.secret_fn && !type_holds_secret(self.module, ty) && !self.module.holds_view(ty) && !self.module.needs_drop(ty) && !self.module.contains_decimal(ty)
    }

    /// Fresh value `e` (operands at `reads..`) may move ahead of the statement: an allocation
    /// after no write, a user call after nothing but literals and reads of locals it cannot write.
    fn may_hoist(&self, e: &MirExpr, pure: bool, opaque: bool, reads: usize) -> bool {
        match &e.kind {
            MirExprKind::Call { args, .. } => {
                let before = self.reads.get(..reads).unwrap_or_default();
                !opaque && !args.iter().any(|a| matches!(a, MirArg::Place(p) if before.contains(&p.local)))
            }
            _ => pure,
        }
    }
}

// @sace-calls fresh_result
// @sace-calls holds_leaf
// @sace-calls releasable_type
/// A fresh owned handle value: an allocating builtin, or a user call returning a releasable value.
fn fresh_candidate(module: &MirModule, e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Runtime { symbol, .. } => fresh_result(module, symbol, &e.ty) && holds_leaf(module, &e.ty, 0),
        MirExprKind::Call { .. } => releasable_type(module, &e.ty),
        _ => false,
    }
}

// @sace-calls fresh_candidate
// @sace-calls eager_kids
/// `true` if `e` holds a user call [`Hoist::walk`] may hoist; collects the `edit` / `take` places
/// of every such call into `places`.
fn call_scan(module: &MirModule, e: &mut MirExpr, places: &mut Vec<String>) -> bool {
    let mut has = false;
    if fresh_candidate(module, e)
        && let MirExprKind::Call { args, .. } = &e.kind
    {
        places.extend(args.iter().filter_map(|a| match a {
            MirArg::Place(p) => Some(p.local.clone()),
            MirArg::Value(_) => None,
        }));
        has = true;
    }
    for kid in eager_kids(e) {
        has |= call_scan(module, kid, places);
    }
    has
}

/// The operands [`Hoist::walk`] visits, in evaluation order: none inside a view or an `Own`
/// form, and only the left one of `and` / `or`.
fn eager_kids(e: &mut MirExpr) -> Vec<&mut MirExpr> {
    match &mut e.kind {
        MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x) => vec![&mut **x],
        MirExprKind::Binary { op: BinOp::And | BinOp::Or, lhs, .. } => vec![&mut **lhs],
        MirExprKind::Binary { lhs: a, rhs: b, .. } | MirExprKind::ArrayGet { array: a, index: b } | MirExprKind::Rotate { value: a, count: b, .. }
        | MirExprKind::Wrapping { lhs: a, rhs: b, .. } => vec![&mut **a, &mut **b],
        MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter_mut().map(|(_, v)| v).collect(),
        MirExprKind::ArrayLit(items) | MirExprKind::Runtime { args: items, .. } => items.iter_mut().collect(),
        MirExprKind::Call { args, .. } => args.iter_mut().filter_map(|a| match a {
            MirArg::Value(v) => Some(v),
            MirArg::Place(_) => None,
        }).collect(),
        _ => Vec::new(),
    }
}

// @sace-calls writes
/// `e` itself may write state: a user call, a writing builtin, an `Own` form or a view, or the
/// unwalked right operand of `and` / `or`.
fn effectful(kind: &MirExprKind) -> bool {
    match kind {
        MirExprKind::Binary { op, .. } => matches!(op, BinOp::And | BinOp::Or),
        MirExprKind::Runtime { symbol, .. } => writes(symbol),
        MirExprKind::Call { .. } | MirExprKind::OwnNew(_) | MirExprKind::Unbox { .. } | MirExprKind::DeepClone(_) | MirExprKind::View { .. } => true,
        _ => false,
    }
}

/// `e` itself reads no state and cannot trap: a literal, a local, a field or a constructor.
fn transparent(kind: &MirExprKind) -> bool {
    matches!(
        kind,
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero
            | MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_)
    )
}

/// `true` unless runtime `symbol` only reads or allocates (string ops, container lengths and
/// element reads, fresh containers and clones, decimal arithmetic, hashing): it mutates a
/// container, drops, prints, reads a reference count or touches the error flags. Builtins (and
/// their direct twins) say so in `BUILTIN_SPECS` (`pure_for_hoist`); of the other runtime
/// symbols only string, hashing and decimal ops outside the frame-release protocol are pure.
// @sace-calls lookup_builtin_by_rt
fn writes(symbol: &str) -> bool {
    if let Some(spec) = lookup_builtin_by_rt(symbol) {
        return !spec.pure_for_hoist;
    }
    match symbol.strip_prefix("sal_rt_").and_then(|s| s.split_once('_')) {
        Some(("str" | "hash", _)) => false,
        Some(("dec", verb)) => matches!(verb, "drop" | "mark" | "keep" | "release_from"),
        _ => true,
    }
}

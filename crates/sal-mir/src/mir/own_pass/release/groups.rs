//! Alias groups of the scope-exit release pass ([`super`]): which locals may be released.
//!
//! A flow-insensitive union-find joins every two locals that may hold the same handle without a
//! runtime `rc` bump: plain copies, field / element loads and stores, constructor fields, match
//! bindings and their scrutinee, user-call arguments with each other and with the call result,
//! views and `Own` payloads. Runtime builtins never join (a container write retains its child,
//! R1; every other builtin copies or returns a fresh handle). A group is *pinned* (never
//! released) when one member is a parameter, an `Own` holder or the `Drop` target of an `Own`
//! value (a `Secret` scrub `Drop` only marks or zeroes, so a scrubbed `Secret<String>` is still
//! released after it, which zeroes its bytes); when a value of the group is returned, stored as
//! an un-retained `String` / `Bytes` word in a container, boxed, or read from a container or a
//! slice (a borrowed `R5` read, unless it is the fresh `$al` alias `poly.rs` builds over a value
//! with no un-retained word); or when no declaring block of the group encloses all the others. Else
//! the members declared in that outermost block are released when it ends (members declared
//! in nested blocks die first and only alias the same handles or leak, never dangle).

use super::{fresh_result, handle_leaf, releasable_type};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType, ViewOp};
use sal_core::builtins::slot_rules::SlotLeaf;
use sal_core::builtins::{lookup_builtin_by_rt, types};
use std::collections::{BTreeMap, BTreeSet};

/// The release decisions of one function.
pub(in crate::mir::own_pass) struct Plan {
    /// Declared locals released at their scope's exits.
    pub(in crate::mir::own_pass) releasable: BTreeSet<String>,
    /// Released single-handle locals alone in their group: an overwrite releases the old handle.
    pub(in crate::mir::own_pass) reassign: BTreeSet<String>,
}

/// What a value expression may carry: the locals whose handles it may hold, and whether it
/// holds a handle borrowed from a container or box.
#[derive(Default)]
struct Carried {
    names: Vec<String>,
    borrowed: bool,
}

struct Facts<'m> {
    module: &'m MirModule,
    parent: BTreeMap<String, String>,
    pinned: BTreeSet<String>,
    /// Declaring block of each `Let` local (`None` once declared in two blocks).
    decl: BTreeMap<String, Option<usize>>,
    types: BTreeMap<String, MirType>,
    /// Enclosing block of each block (the function body has none).
    parents: Vec<Option<usize>>,
}

// @sace-calls rel_block
// @sace-calls rel_root
// @sace-calls releasable_type
// @sace-calls handle_leaf
// @sace-calls rel_outermost
/// Analyse `body` (the hoisted body of `f`).
pub(super) fn plan(module: &MirModule, f: &MirFunction, body: &[MirStmt]) -> Plan {
    let mut facts = Facts { module, parent: BTreeMap::new(), pinned: BTreeSet::new(), decl: BTreeMap::new(), types: BTreeMap::new(), parents: Vec::new() };
    facts.pinned.extend(f.params.iter().map(|p| p.name.clone()));
    facts.rel_block(body, None);
    let mut groups: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let all: BTreeSet<String> = facts.parent.keys().chain(facts.parent.values()).chain(facts.decl.keys()).chain(facts.pinned.iter()).cloned().collect();
    for name in all {
        groups.entry(facts.rel_root(&name)).or_default().push(name);
    }
    let mut out = Plan { releasable: BTreeSet::new(), reassign: BTreeSet::new() };
    for members in groups.values() {
        let blocks: Option<BTreeSet<usize>> = members.iter().filter_map(|m| facts.decl.get(m).copied()).collect();
        let outer = blocks.and_then(|b| facts.rel_outermost(&b));
        let Some(outer) = outer.filter(|_| !members.iter().any(|m| facts.pinned.contains(m))) else { continue };
        for m in members {
            let Some(ty) = facts.types.get(m).filter(|_| facts.decl.get(m) == Some(&Some(outer))) else { continue };
            if !releasable_type(module, ty) {
                continue;
            }
            out.releasable.insert(m.clone());
            if members.len() == 1 && handle_leaf(ty) && !m.starts_with('$') {
                out.reassign.insert(m.clone());
            }
        }
    }
    out
}

/// `true` if a value of `ty` may hold any runtime handle (owned, borrowed or viewed).
fn holds_any(module: &MirModule, ty: &MirType, depth: usize) -> bool {
    if depth > 32 {
        return true;
    }
    match ty {
        MirType::Container(family, _) => family != "Id",
        MirType::String | MirType::Bytes | MirType::Handle | MirType::Own(_) | MirType::Slice(_) | MirType::StrSlice => true,
        MirType::Array(elem, _) => holds_any(module, elem, depth + 1),
        MirType::Record(n) => module.records.get(n).is_some_and(|r| r.fields.iter().any(|f| holds_any(module, &f.ty, depth + 1))),
        MirType::Choice(n) => module.choices.get(n).is_some_and(|c| c.variants.iter().any(|v| v.fields.iter().any(|f| holds_any(module, &f.ty, depth + 1)))),
        _ => false,
    }
}

/// `true` if a container slot of `ty` stores a handle the runtime does not retain (anything but
/// a child `List` / `Map` / `Set` / `Queue`, e.g. a `String` word).
pub(super) fn holds_unretained(module: &MirModule, ty: &MirType, depth: usize) -> bool {
    if depth > 32 {
        return true;
    }
    match ty {
        MirType::Container(family, _) => !matches!(types::slot_leaf(family), Some(SlotLeaf::CowChild | SlotLeaf::PoolId)),
        MirType::String | MirType::Bytes | MirType::Handle | MirType::Own(_) | MirType::Slice(_) | MirType::StrSlice => true,
        MirType::Array(elem, _) => holds_unretained(module, elem, depth + 1),
        MirType::Record(n) => module.records.get(n).is_some_and(|r| r.fields.iter().any(|f| holds_unretained(module, &f.ty, depth + 1))),
        MirType::Choice(n) => module.choices.get(n).is_some_and(|c| c.variants.iter().any(|v| v.fields.iter().any(|f| holds_unretained(module, &f.ty, depth + 1)))),
        _ => false,
    }
}

/// A runtime container op (`List` / `Map` / `Set` / `Queue` / `Pool`, incl. direct twins).
// @sace-calls lookup_builtin_by_rt
fn container_op(symbol: &str) -> bool {
    lookup_builtin_by_rt(symbol).is_some_and(|spec| spec.container.is_some())
}

// @sace-calls holds_unretained
/// `$al` is the fresh `R5` alias `poly.rs` builds from a borrowed `$rd` read: copying the read
/// in first (then replacing each live child by its own alias) does not share a handle. Only a
/// copy straight from `$rd` seeds (never `$al = $al.N`, which shares the alias), and only for a
/// value with no un-retained word: a `String` copied out of the container stays borrowed, so
/// the alias is pinned with the read (Neon B P0-1).
fn alias_seed(module: &MirModule, target: &str, value: &MirExpr) -> bool {
    target.starts_with("$al") && matches!(&value.kind, MirExprKind::Local(src) if src.starts_with("$rd")) && !holds_unretained(module, &value.ty, 0)
}

impl Facts<'_> {
    fn rel_root(&self, name: &str) -> String {
        let mut cur = name;
        while let Some(next) = self.parent.get(cur) {
            cur = next;
        }
        cur.to_string()
    }

    // @sace-calls rel_root
    fn rel_union(&mut self, a: &str, b: &str) {
        let (ra, rb) = (self.rel_root(a), self.rel_root(b));
        if ra != rb {
            self.parent.insert(ra, rb);
        }
    }

    // @sace-calls rel_stmt
    fn rel_block(&mut self, stmts: &[MirStmt], parent: Option<usize>) {
        let id = self.parents.len();
        self.parents.push(parent);
        for stmt in stmts {
            self.rel_stmt(stmt, id);
        }
    }

    /// The block of `blocks` enclosing all the others, if any: a group dies with it, since
    /// members declared in nested blocks are dead by then (only that block's members release).
    fn rel_outermost(&self, blocks: &BTreeSet<usize>) -> Option<usize> {
        let encloses = |outer: usize, mut b: usize| loop {
            if b == outer {
                return true;
            }
            match self.parents.get(b).copied().flatten() {
                Some(up) => b = up,
                None => return false,
            }
        };
        blocks.iter().copied().find(|&o| blocks.iter().all(|&b| encloses(o, b)))
    }

    // @sace-calls rel_block
    // @sace-calls rel_flow
    // @sace-calls rel_scan
    // @sace-calls rel_carried
    // @sace-calls rel_union
    // @sace-calls holds_any
    fn rel_stmt(&mut self, stmt: &MirStmt, block: usize) {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                let first = self.decl.insert(name.clone(), Some(block)).is_none();
                if !first {
                    self.decl.insert(name.clone(), None);
                }
                self.types.insert(name.clone(), ty.clone());
                if self.module.needs_drop(ty) {
                    self.pinned.insert(name.clone());
                }
                self.rel_flow(name, holds_any(self.module, ty, 0), value);
                self.rel_scan(value);
            }
            MirStmt::Assign { place, value } => {
                let holds = !place.fields.is_empty() || holds_any(self.module, &place.ty, 0);
                self.rel_flow(&place.local, holds, value);
                self.rel_scan(value);
            }
            MirStmt::ArraySet { place, index, value } => {
                self.rel_flow(&place.local, true, value);
                self.rel_scan(index);
                self.rel_scan(value);
            }
            MirStmt::If { cond, then_body, else_body } => {
                self.rel_scan(cond);
                self.rel_block(then_body, Some(block));
                self.rel_block(else_body, Some(block));
            }
            MirStmt::While { cond, body } => {
                self.rel_scan(cond);
                self.rel_block(body, Some(block));
            }
            MirStmt::ForRange { start, end, body, .. } => {
                self.rel_scan(start);
                self.rel_scan(end);
                self.rel_block(body, Some(block));
            }
            MirStmt::Match { scrutinee, arms } => {
                self.rel_scan(scrutinee);
                let src = self.rel_carried(scrutinee);
                for arm in arms {
                    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                        for b in bindings.iter().filter(|b| holds_any(self.module, &b.ty, 0)) {
                            src.names.iter().for_each(|n| self.rel_union(&b.local, n));
                            if src.borrowed {
                                self.pinned.insert(b.local.clone());
                            }
                        }
                    }
                    self.rel_block(&arm.body, Some(block));
                }
            }
            MirStmt::TrapIf { cond, .. } => self.rel_scan(cond),
            MirStmt::Return(Some(e)) => {
                let c = self.rel_carried(e);
                self.pinned.extend(c.names);
                self.rel_scan(e);
            }
            MirStmt::Expr(e) => self.rel_scan(e),
            MirStmt::Drop(place) if self.module.needs_drop(&place.ty) => {
                self.pinned.insert(place.local.clone());
            }
            MirStmt::Return(None) | MirStmt::Drop(_) | MirStmt::Break | MirStmt::Continue => {}
        }
    }

    // @sace-calls alias_seed
    // @sace-calls rel_carried
    // @sace-calls rel_union
    /// `target` (holding handles if `holds`) receives `value`.
    fn rel_flow(&mut self, target: &str, holds: bool, value: &MirExpr) {
        if !holds || alias_seed(self.module, target, value) {
            return;
        }
        let c = self.rel_carried(value);
        if c.borrowed {
            self.pinned.insert(target.to_string());
        }
        for n in &c.names {
            self.rel_union(target, n);
        }
    }

    // @sace-calls holds_any
    // @sace-calls fresh_result
    // @sace-calls carry_into
    /// What value `e` may carry (empty for a value of a handle-free type).
    fn rel_carried(&self, e: &MirExpr) -> Carried {
        let mut out = Carried::default();
        if holds_any(self.module, &e.ty, 0) {
            self.carry_into(e, &mut out);
        }
        out
    }

    // @sace-calls rel_carried
    fn carry_into(&self, e: &MirExpr, out: &mut Carried) {
        let add = |c: Carried, out: &mut Carried| {
            out.names.extend(c.names);
            out.borrowed |= c.borrowed;
        };
        match &e.kind {
            MirExprKind::Local(n) => out.names.push(n.clone()),
            MirExprKind::Field { base, .. } | MirExprKind::ArrayGet { array: base, .. } => add(self.rel_carried(base), out),
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
                fields.iter().for_each(|(_, v)| add(self.rel_carried(v), out));
            }
            // A slice element is borrowed from the viewed storage, like a container read (P0-4).
            MirExprKind::View { op: ViewOp::SliceGet, .. } => out.borrowed = true,
            MirExprKind::ArrayLit(items) | MirExprKind::View { args: items, .. } => items.iter().for_each(|v| add(self.rel_carried(v), out)),
            MirExprKind::Call { args, .. } => {
                for a in args {
                    match a {
                        MirArg::Value(v) => add(self.rel_carried(v), out),
                        MirArg::Place(p) => out.names.push(p.local.clone()),
                    }
                }
            }
            MirExprKind::Runtime { symbol, .. } => out.borrowed |= !fresh_result(self.module, symbol, &e.ty),
            MirExprKind::Unbox { boxed, take } => {
                add(self.rel_carried(boxed), out);
                out.borrowed |= !take;
            }
            MirExprKind::OwnNew(x) | MirExprKind::DeepClone(x) | MirExprKind::Cast(x) => add(self.rel_carried(x), out),
            _ => {}
        }
    }

    // @sace-calls rel_carried
    // @sace-calls rel_union
    // @sace-calls container_op
    // @sace-calls holds_unretained
    /// Joins and pins caused anywhere inside `e`: the arguments of a user call share handles
    /// (a callee may store one in an `edit` argument or return it); an un-retained handle
    /// written into a container, or a value boxed by `own`, outlives every local.
    fn rel_scan(&mut self, e: &MirExpr) {
        match &e.kind {
            MirExprKind::Call { args, .. } => {
                let mut group = Carried::default();
                for a in args {
                    match a {
                        MirArg::Value(v) => {
                            let c = self.rel_carried(v);
                            group.names.extend(c.names);
                            group.borrowed |= c.borrowed;
                            self.rel_scan(v);
                        }
                        MirArg::Place(p) => group.names.push(p.local.clone()),
                    }
                }
                for pair in group.names.windows(2) {
                    if let [a, b] = pair {
                        self.rel_union(a, b);
                    }
                }
                if group.borrowed {
                    self.pinned.extend(group.names);
                }
            }
            MirExprKind::Runtime { symbol, args, .. } => {
                let store = container_op(symbol);
                for (idx, a) in args.iter().enumerate() {
                    if store && idx > 0 && holds_unretained(self.module, &a.ty, 0) {
                        let c = self.rel_carried(a);
                        self.pinned.extend(c.names);
                    }
                    self.rel_scan(a);
                }
            }
            MirExprKind::OwnNew(x) => {
                let c = self.rel_carried(x);
                self.pinned.extend(c.names);
                self.rel_scan(x);
            }
            MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x)
            | MirExprKind::Unbox { boxed: x, .. } | MirExprKind::DeepClone(x) => self.rel_scan(x),
            MirExprKind::Binary { lhs, rhs, .. } | MirExprKind::Wrapping { lhs, rhs, .. } | MirExprKind::ArrayGet { array: lhs, index: rhs }
            | MirExprKind::Rotate { value: lhs, count: rhs, .. } => {
                self.rel_scan(lhs);
                self.rel_scan(rhs);
            }
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => fields.iter().for_each(|(_, v)| self.rel_scan(v)),
            MirExprKind::ArrayLit(items) | MirExprKind::View { args: items, .. } => items.iter().for_each(|v| self.rel_scan(v)),
            _ => {}
        }
    }
}

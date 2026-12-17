//! Alias groups of the scope-exit release pass ([`super`]): which locals may be released.
//!
//! A flow-insensitive union-find joins every two locals that may hold the same handle without a
//! runtime `rc` bump: plain copies, field / element loads and stores, constructor fields, match
//! bindings and their scrutinee, user-call arguments with each other and with the call result
//! (never those of a trusted `sal_std_*` extern, whose results are fresh),
//! views and `Own` payloads. Runtime builtins never join (a container write retains its child,
//! R1; every other builtin copies or returns a fresh handle). A group is *pinned* (never
//! released) when one member is a parameter, an `Own` holder or the `Drop` target of an `Own`
//! value (a `Secret` scrub `Drop` only marks or zeroes, so a scrubbed `Secret<String>` is still
//! released after it, which zeroes its bytes); when a value of the group is stored as
//! an un-retained handle word (not a child container or `String`) in a container, boxed, or read from a container or a
//! slice (a borrowed `R5` read, unless it is the fresh `$al` alias `poly.rs` builds over a value
//! with no un-retained word); or when no declaring block of the group encloses all the others. Else
//! the members declared in that outermost block are released when it ends (members declared
//! in nested blocks die first and only alias the same handles or leak, never dangle). A group
//! whose value is returned (and is otherwise unpinned) has no scope-exit release, but a lone
//! single-handle local of it still releases each value an overwrite replaced (`var out = ""; ..
//! out = stringConcat(out, ..); return out` leaked every intermediate `String` before).
//! A call of a user function whose returned value never carries a handle of its arguments
//! ([`guards::fresh_returning`]) joins no group with its result, like a `sal_std_*` extern;
//! [`guards`] also releases members a parameter or a longer-lived local pins, with that handle
//! as the release `keep`.

mod guards;

use super::super::links::AliasGroups;
use super::{fresh_result, handle_leaf, releasable_type, std_extern_call};
use crate::mir::refs::expr_children;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType, ViewOp};
use sal_core::ast::ParamMode;
use sal_core::builtins::slot_rules::SlotLeaf;
use sal_core::builtins::{lookup_builtin_by_rt, types};
use std::collections::{BTreeMap, BTreeSet};

pub(super) use guards::{fresh_returning, fresh_value};

/// The release decisions of one function.
pub(in crate::mir::own_pass) struct Plan {
    /// Declared locals released at their scope's exits.
    pub(in crate::mir::own_pass) releasable: BTreeSet<String>,
    /// Released single-handle locals alone in their group (but for read-once temporaries): an
    /// overwrite releases the old handle, then every single-handle read-once temporary of the
    /// group (name, type) the overwriting statement reads (e.g. the `R5` `$al` copy handed to a
    /// user call in `out = keepFirst(out, listGet(xs, 1))`, dead once the statement ends).
    pub(in crate::mir::own_pass) reassign: BTreeMap<String, Reassign>,
    /// Released locals that alone hold every value they ever hold: the rest of their group is
    /// single-use staging moves (`$new` / `$rel`) of fresh values, and nothing flowing into the
    /// group carries another local. A scrub `Drop` of one ends its value, so the value is
    /// released right there (an overwrite in a loop frees the old value each iteration).
    pub(in crate::mir::own_pass) lone: BTreeSet<String>,
    /// Declared locals released at their scope's exits with `keep` = the one plain handle of
    /// their group that may outlive them (a parameter or a local of an enclosing block).
    pub(in crate::mir::own_pass) guarded: BTreeMap<String, (String, MirType)>,
}

/// The overwrite releases of a `reassign` local.
pub(in crate::mir::own_pass) struct Reassign {
    /// Single-handle read-once temporaries of its group (name, type).
    pub(in crate::mir::own_pass) temps: Vec<(String, MirType)>,
    /// The one parameter of its group: only an overwrite by a fresh value releases, with `keep`
    /// = the parameter (the old value may be the caller's).
    pub(in crate::mir::own_pass) guard: Option<(String, MirType)>,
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
    /// User functions whose returned value never carries a handle of their arguments.
    fresh: &'m BTreeSet<String>,
    groups: AliasGroups,
    pinned: BTreeSet<String>,
    /// `read` parameters (never reassigned) and their types: the caller owns their handles.
    params: BTreeMap<String, MirType>,
    /// Declaration order of each `Let` local.
    seq: BTreeMap<String, usize>,
    /// Locals some `Drop` targets (scrubbed or dropped values release only the classic way).
    scrubbed: BTreeSet<String>,
    /// A `return` may hand out a handle borrowed from a container, slice or box.
    ret_borrowed: bool,
    /// Locals whose current value a `return` hands out: their group keeps its last value (no
    /// scope-exit release), but each value an overwrite replaced is dead and still released.
    returned: BTreeSet<String>,
    /// Declaring block of each `Let` local (`None` once declared in two blocks).
    decl: BTreeMap<String, Option<usize>>,
    types: BTreeMap<String, MirType>,
    /// Enclosing block of each block (the function body has none).
    parents: Vec<Option<usize>>,
    /// Locals carried by each value stored into a local (whole or in part).
    inflow: BTreeMap<String, BTreeSet<String>>,
}

/// A read-once temporary: an operand spill (`$t`, `branch.rs` / `array_get.rs`), an earlier
/// operand copied ahead of a later one's preamble (e.g. the `R5` read of `out = stringConcat(out,
/// listGet(xs, i))`), or the fresh `R5` alias of a read (`$al`, `poly.rs`), which stands in for
/// the read expression itself. Each is read only by the statement it was made for, and an
/// overwrite of a local in its group releases the old handle only after that statement, so the
/// temporary never sees a released value (its own later release of the handle is a no-op).
fn read_once(name: &str) -> bool {
    ["$t", "$al"].iter().any(|base| name.strip_prefix(base).is_some_and(|rest| rest.is_empty() || rest.starts_with('.')))
}

/// A compiler staging move (`$new` overwrite value, hoisted `$rel` fresh value): read once,
/// right where it is declared, then dead.
fn staging(name: &str) -> bool {
    name.starts_with("$new") || name.starts_with("$rel")
}

// @sace-calls groups
// @sace-calls read_once
// @sace-calls scan
// @sace-calls guard_group
/// Analyse `body` (the hoisted body of `f`); `fresh` are the fresh-returning user functions.
pub(super) fn plan(module: &MirModule, fresh: &BTreeSet<String>, f: &MirFunction, body: &[MirStmt]) -> Plan {
    let facts = Facts::scan(module, fresh, f, body);
    let groups = facts.groups.groups(facts.decl.keys().chain(&facts.pinned).chain(&facts.returned).chain(facts.params.keys()));
    let mut out = Plan { releasable: BTreeSet::new(), reassign: BTreeMap::new(), lone: BTreeSet::new(), guarded: BTreeMap::new() };
    for members in groups.values() {
        // A returned group keeps its final value, so only its overwrites release (`keep` = new).
        let returned = members.iter().any(|m| facts.returned.contains(m));
        facts.guard_group(members, returned, &mut out);
        let fed_fresh = |m: &String| facts.inflow.get(m).is_none_or(|from| from.iter().all(|n| staging(n)));
        let lone = members.iter().filter(|m| !staging(m)).count() == 1 && members.iter().all(fed_fresh);
        let blocks: Option<BTreeSet<usize>> = members.iter().filter_map(|m| facts.decl.get(m).copied()).collect();
        let outer = blocks.and_then(|b| facts.rel_outermost(&b));
        let Some(outer) = outer.filter(|_| !members.iter().any(|m| facts.pinned.contains(m) || facts.params.contains_key(m))) else { continue };
        let released = |m: &String| facts.types.get(m).filter(|ty| facts.decl.get(m) == Some(&Some(outer)) && releasable_type(module, ty));
        // A released `lone` local releases every value its staging moves hand it.
        let owner = members.iter().find(|m| !staging(m)).filter(|m| lone && released(m).is_some());
        for m in members {
            let Some(ty) = released(m) else { continue };
            if owner.is_some() && staging(m) {
                continue;
            }
            if !returned {
                out.releasable.insert(m.clone());
            }
            if members.iter().all(|o| o == m || read_once(o)) && handle_leaf(ty) && !m.starts_with('$') {
                let temps = members.iter().filter(|o| *o != m).filter_map(|o| facts.types.get(o).filter(|t| handle_leaf(t)).map(|t| (o.clone(), t.clone())));
                out.reassign.insert(m.clone(), Reassign { temps: temps.collect(), guard: None });
            }
            if owner == Some(m) && !returned {
                out.lone.insert(m.clone());
            }
        }
    }
    out
}

/// `true` if a value of `ty` may hold any runtime handle (owned, borrowed or viewed).
fn holds_any(module: &MirModule, ty: &MirType) -> bool {
    module.type_any(ty, 32, true, &|t| match t {
        MirType::Container(family, _) => Some(family != "Id"),
        MirType::String | MirType::Bytes | MirType::Handle | MirType::Own(_) | MirType::Slice(_) | MirType::StrSlice => Some(true),
        _ => None,
    })
}

/// `true` if a container slot of `ty` stores a handle the runtime does not retain (anything but
/// a child `List` / `Map` / `Set` / `Queue` or a `String`, which the runtime stores as its own
/// copy, e.g. a function handle word).
pub(super) fn holds_unretained(module: &MirModule, ty: &MirType) -> bool {
    module.type_any(ty, 32, true, &|t| match t {
        MirType::Container(family, _) => Some(!matches!(types::slot_leaf(family), Some(SlotLeaf::CowChild | SlotLeaf::PoolId))),
        MirType::String => Some(false),
        MirType::Bytes | MirType::Handle | MirType::Own(_) | MirType::Slice(_) | MirType::StrSlice => Some(true),
        _ => None,
    })
}

/// A runtime container op (`List` / `Map` / `Set` / `Queue` / `Pool`, incl. direct twins).
fn container_op(symbol: &str) -> bool {
    lookup_builtin_by_rt(symbol).is_some_and(|spec| spec.container.is_some())
}

/// `$al` is the fresh `R5` alias `poly.rs` builds from a borrowed `$rd` read: copying the read
/// in first (then replacing each live child by its own alias) does not share a handle. Only a
/// copy straight from `$rd` seeds (never `$al = $al.N`, which shares the alias), and only for a
/// value with no un-retained word: an un-retained handle copied out of the container stays borrowed, so
/// the alias is pinned with the read (Neon B P0-1).
fn alias_seed(module: &MirModule, target: &str, value: &MirExpr) -> bool {
    target.starts_with("$al") && matches!(&value.kind, MirExprKind::Local(src) if src.starts_with("$rd")) && !holds_unretained(module, &value.ty)
}

impl<'m> Facts<'m> {
    /// Every fact of `body` (of `f`): `read` parameters are tracked apart, any other is pinned.
    fn scan(module: &'m MirModule, fresh: &'m BTreeSet<String>, f: &MirFunction, body: &[MirStmt]) -> Self {
        let mut facts = Facts {
            module,
            fresh,
            groups: AliasGroups::default(),
            pinned: BTreeSet::new(),
            params: BTreeMap::new(),
            seq: BTreeMap::new(),
            scrubbed: BTreeSet::new(),
            ret_borrowed: false,
            returned: BTreeSet::new(),
            decl: BTreeMap::new(),
            types: BTreeMap::new(),
            parents: Vec::new(),
            inflow: BTreeMap::new(),
        };
        for p in &f.params {
            if p.mode == ParamMode::Read {
                facts.params.insert(p.name.clone(), p.ty.clone());
            } else {
                facts.pinned.insert(p.name.clone());
            }
        }
        facts.rel_block(body, None);
        facts
    }

    fn rel_block(&mut self, stmts: &[MirStmt], parent: Option<usize>) {
        let id = self.parents.len();
        self.parents.push(parent);
        for stmt in stmts {
            self.rel_stmt(stmt, id);
        }
    }

    /// The block of `blocks` enclosing all the others, if any: a group dies with it, since
    /// members declared in nested blocks are dead by then (only that block's members release).
    // @sace-calls rel_encloses
    fn rel_outermost(&self, blocks: &BTreeSet<usize>) -> Option<usize> {
        blocks.iter().copied().find(|&o| blocks.iter().all(|&b| self.rel_encloses(o, b)))
    }

    /// `true` if block `outer` is block `b` or encloses it.
    fn rel_encloses(&self, outer: usize, mut b: usize) -> bool {
        loop {
            if b == outer {
                return true;
            }
            match self.parents.get(b).copied().flatten() {
                Some(up) => b = up,
                None => return false,
            }
        }
    }

    // @sace-calls param_written
    fn rel_stmt(&mut self, stmt: &MirStmt, block: usize) {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                let first = self.decl.insert(name.clone(), Some(block)).is_none();
                if first {
                    self.seq.insert(name.clone(), self.seq.len());
                } else {
                    self.decl.insert(name.clone(), None);
                }
                self.types.insert(name.clone(), ty.clone());
                if self.module.needs_drop(ty) {
                    self.pinned.insert(name.clone());
                }
                self.rel_flow(name, holds_any(self.module, ty), value);
                self.rel_scan(value);
            }
            MirStmt::Assign { place, value } => {
                self.param_written(&place.local);
                let holds = !place.fields.is_empty() || holds_any(self.module, &place.ty);
                self.rel_flow(&place.local, holds, value);
                self.rel_scan(value);
            }
            MirStmt::ArraySet { place, index, value } => {
                self.param_written(&place.local);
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
                        for b in bindings.iter().filter(|b| holds_any(self.module, &b.ty)) {
                            src.names.iter().for_each(|n| self.groups.union(&b.local, n));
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
                self.ret_borrowed |= c.borrowed;
                self.returned.extend(c.names);
                self.rel_scan(e);
            }
            MirStmt::Expr(e) => self.rel_scan(e),
            MirStmt::Drop(place) => {
                if self.module.needs_drop(&place.ty) {
                    self.pinned.insert(place.local.clone());
                }
                self.scrubbed.insert(place.local.clone());
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => {}
        }
    }

    /// A written parameter no longer holds the caller's handle only: its group stays pinned.
    fn param_written(&mut self, local: &str) {
        if self.params.remove(local).is_some() {
            self.pinned.insert(local.to_string());
        }
    }

    // @sace-calls union
/// `target` (holding handles if `holds`) receives `value`.
    fn rel_flow(&mut self, target: &str, holds: bool, value: &MirExpr) {
        if !holds || alias_seed(self.module, target, value) {
            return;
        }
        let c = self.rel_carried(value);
        if c.borrowed {
            self.pinned.insert(target.to_string());
        }
        self.inflow.entry(target.to_string()).or_default().extend(c.names.iter().cloned());
        for n in &c.names {
            self.groups.union(target, n);
        }
    }

    /// What value `e` may carry (empty for a value of a handle-free type).
    fn rel_carried(&self, e: &MirExpr) -> Carried {
        let mut out = Carried::default();
        if holds_any(self.module, &e.ty) {
            self.carry_into(e, &mut out);
        }
        out
    }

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
            // A trusted `sal_std_*` extern or a fresh-returning user function returns fresh
            // handles, never one of its arguments.
            MirExprKind::Call { callee, .. } if std_extern_call(self.module, callee) || self.fresh.contains(callee) => {}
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

    /// Joins and pins caused anywhere inside `e`: the arguments of a user call share handles
    /// (a callee may store one in an `edit` argument or return it); an un-retained handle
    /// written into a container, or a value boxed by `own`, outlives every local.
    fn rel_scan(&mut self, e: &MirExpr) {
        match &e.kind {
            // Nor does it keep one: its arguments join no group.
            MirExprKind::Call { callee, args } if std_extern_call(self.module, callee) => {
                args.iter().filter_map(|a| if let MirArg::Value(v) = a { Some(v) } else { None }).for_each(|v| self.rel_scan(v));
            }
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
                self.groups.union_all(&group.names);
                if group.borrowed {
                    self.pinned.extend(group.names);
                }
            }
            MirExprKind::Runtime { symbol, args, .. } => {
                let store = container_op(symbol);
                for (idx, a) in args.iter().enumerate() {
                    if store && idx > 0 && holds_unretained(self.module, &a.ty) {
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
            _ => expr_children(e).into_iter().for_each(|c| self.rel_scan(c)),
        }
    }
}

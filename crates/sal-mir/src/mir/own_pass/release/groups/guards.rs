//! Guarded releases of the scope-exit release pass: alias groups a parameter or a longer-lived
//! local used to pin whole, and fresh-returning user calls.
//!
//! [`fresh_returning`] finds the user functions whose returned value never carries a handle of
//! their arguments: no returned local shares a group with a parameter or a pinned local, no
//! `return` hands out a borrowed handle, and the result type holds no box, view or raw handle
//! word. A `String` read from a container is its own `R5` copy, so `renderOnce(xs: List<String>)`
//! accumulating `listGet` reads returns a fresh `String`, and its call result joins no group with
//! `xs` (`let frame = renderOnce(xs)` in a loop leaked one `String` per iteration). It starts
//! from no function and adds the ones proved fresh over callees already proved, until nothing
//! changes, so a recursive or extern callee stays joined with its arguments (fail closed).
//!
//! [`Facts::guard_group`] then releases, in a group pinned only by `read` parameters (never
//! written) or by locals of enclosing blocks, a member that has exactly one such longer-lived
//! *plain* member (a `String` / `Bytes`, or a container whose elements hold no un-retained handle
//! word, so it can hold no other local's handle): at its block's exits with that handle as the
//! `keep` (`let r = keepFirst(outer, fresh)` in a loop frees `fresh`, and `r` only when it is not
//! `outer`), and, for a single-handle local whose group is that one parameter plus read-once
//! temporaries, at an overwrite by a fresh value with the parameter as `keep` (`var out = seed;
//! for .. out = stringConcat(out, "x") end` frees every intermediate but never `seed`). Groups
//! with a pin of another kind, a `Drop` target, or a member not declared exactly once stay as
//! they were. A returned group keeps every scope-exit value (only its overwrites release).

use super::super::{fresh_result, handle_leaf, releasable_type, std_extern_call};
use super::{Facts, Plan, Reassign, holds_unretained, read_once};
use crate::mir::{MirExpr, MirExprKind, MirModule, MirType};
use std::collections::BTreeSet;

// @sace-calls returns_fresh
/// The user functions of `module` whose returned value never carries a handle of an argument.
pub(in crate::mir::own_pass) fn fresh_returning(module: &MirModule) -> BTreeSet<String> {
    let mut fresh = BTreeSet::new();
    for _ in 0..=module.functions.len() {
        let found: Vec<String> =
            module.functions.iter().filter(|f| !fresh.contains(&f.name) && returns_fresh(module, &fresh, f)).map(|f| f.name.clone()).collect();
        if found.is_empty() {
            break;
        }
        fresh.extend(found);
    }
    fresh
}

// @sace-calls scan
// @sace-calls plain_result
/// `true` if `f` returns only fresh handles, given the fresh-returning callees `fresh`.
fn returns_fresh(module: &MirModule, fresh: &BTreeSet<String>, f: &crate::mir::MirFunction) -> bool {
    if !plain_result(module, &f.ret) {
        return false;
    }
    let facts = Facts::scan(module, fresh, f, &f.body);
    if facts.ret_borrowed {
        return false;
    }
    let groups = facts.groups.groups(facts.returned.iter());
    !groups.values().any(|members| {
        members.iter().any(|m| facts.returned.contains(m)) && members.iter().any(|m| facts.pinned.contains(m) || facts.params.contains_key(m))
    })
}

/// A result type holding no `Own` box, view or raw handle word (only owned, releasable handles).
fn plain_result(module: &MirModule, ty: &MirType) -> bool {
    !module.type_any(ty, 32, true, &|t| match t {
        MirType::Own(_) | MirType::Slice(_) | MirType::StrSlice | MirType::Handle => Some(true),
        _ => None,
    })
}

// @sace-calls fresh_result
// @sace-calls std_extern_call
/// `true` if `e` is a freshly allocated handle value: it equals no handle that exists before it.
pub(in crate::mir::own_pass) fn fresh_value(module: &MirModule, fresh: &BTreeSet<String>, e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Runtime { symbol, .. } => fresh_result(module, symbol, &e.ty),
        MirExprKind::Call { callee, .. } => std_extern_call(module, callee) || fresh.contains(callee),
        _ => false,
    }
}

// @sace-calls handle_leaf
// @sace-calls holds_unretained
/// A handle that can be a release `keep`: one handle word that holds no other local's handle.
fn plain_guard(module: &MirModule, ty: &MirType) -> bool {
    match ty {
        MirType::String | MirType::Bytes => true,
        MirType::Container(_, args) => handle_leaf(ty) && !args.iter().any(|a| holds_unretained(module, a)),
        _ => false,
    }
}

impl Facts<'_> {
    // @sace-calls plain_guard
    // @sace-calls releasable_type
    // @sace-calls read_once
    // @sace-calls guard_param_overwrites
    // @sace-calls rel_encloses
    // @sace-calls guard_type
    /// Guarded releases of the group `members` into `out` (see the module docs).
    pub(super) fn guard_group(&self, members: &[String], returned: bool, out: &mut Plan) {
        let known = |m: &String| self.params.contains_key(m) || matches!(self.decl.get(m), Some(Some(_)));
        if members.iter().any(|m| self.pinned.contains(m) || self.scrubbed.contains(m) || !known(m)) {
            return;
        }
        self.guard_param_overwrites(members, out);
        if returned {
            return;
        }
        for m in members.iter().filter(|m| !self.params.contains_key(*m)) {
            let (Some(Some(block)), Some(ty), Some(at)) = (self.decl.get(m), self.types.get(m), self.seq.get(m)) else { continue };
            if !releasable_type(self.module, ty) {
                continue;
            }
            // Members live at this member's block exits: parameters, and locals declared earlier
            // in an enclosing block (later or nested ones are not in scope there).
            let outlives = |g: &&String| {
                self.params.contains_key(*g)
                    || matches!((self.decl.get(*g), self.seq.get(*g)), (Some(Some(gb)), Some(gs)) if gb != block && self.rel_encloses(*gb, *block) && gs < at)
            };
            let guards: Vec<&String> = members.iter().filter(|g| *g != m).filter(outlives).collect();
            if let [g] = guards[..]
                && let Some(gty) = self.guard_type(g)
            {
                out.guarded.insert(m.clone(), (g.clone(), gty.clone()));
            }
        }
    }

    // @sace-calls guard_type
    // @sace-calls handle_leaf
    /// `var out = p; .. out = <fresh>`: a single-handle local whose group is one plain parameter
    /// plus read-once temporaries releases each overwritten value unless it is the parameter.
    fn guard_param_overwrites(&self, members: &[String], out: &mut Plan) {
        let params: Vec<&String> = members.iter().filter(|m| self.params.contains_key(*m)).collect();
        let [p] = params[..] else { return };
        let Some(pty) = self.guard_type(p) else { return };
        for m in members.iter().filter(|m| *m != p && !m.starts_with('$')) {
            let single = self.types.get(m).is_some_and(|t| handle_leaf(t) && releasable_type(self.module, t));
            if !single || !members.iter().all(|o| o == m || o == p || read_once(o)) {
                continue;
            }
            let temps = members.iter().filter(|o| *o != m && *o != p).filter_map(|o| self.types.get(o).filter(|t| handle_leaf(t)).map(|t| (o.clone(), t.clone())));
            out.reassign.insert(m.clone(), Reassign { temps: temps.collect(), guard: Some((p.clone(), pty.clone())) });
        }
    }

    /// The type of member `g` if it is a plain handle that can be a release `keep`.
    fn guard_type(&self, g: &str) -> Option<&MirType> {
        self.params.get(g).or_else(|| self.types.get(g)).filter(|t| plain_guard(self.module, t))
    }
}

//! Wave 4A · dead `Err` / `None` and variant erasure (see [`super`] for the fail-closed contract).
//!
//! **Single-variant functions.** A function always returns variant `t` of its `Choice` result when
//!
//! * a certified (Lean kernel, never SMT-only) `ensures` clause of its current facts says so
//!   ([`ensures_variant`], [`Elided::variants`]); the proof holds under the function's
//!   `requires`, which every call meets (checked on entry, certified at every call site, or
//!   certified at the very call a `f$proved` clone serves); or
//! * every `return` it can reach returns a value of known tag `t`: a variant literal, a call of
//!   a single-variant function, or a never-reassigned local bound to one. This is a bounded least
//!   fixpoint ([`MAX_ROUNDS`]) over grounded facts, so mutual recursion alone proves nothing.
//!
//! A `match` arm that cannot match a known scrutinee tag is dead.
//!
//! **Rewrites** ([`rewrite`]; never in a function with secret scrubs):
//!
//! * a `match` on a known tag keeps its first arm matching the tag; every other non-empty arm
//!   becomes one `TRAP_CONTRACT` trap (its error strings, payload copies and handling code are
//!   gone); a live `_` arm, or a scrutinee of an unboxed value, splices the live arm in place;
//! * a proved function's `return` of another variant with an inert payload (pure, terminating,
//!   trap-free: [`rewrite::vt_inert`]) is unreachable and becomes that trap;
//! * an internal (never exported) single-variant function returning a plain built-in `Result` /
//!   `Option` whose live variant carries one plain payload, with every reachable return
//!   unboxable, returns the bare payload `T` ([`Unbox`]): its returns drop the wrapper, a `match`
//!   on its call (or on a never-reassigned local bound to one) binds the bare value and splices
//!   the live arm, and any other use re-wraps the value; its `f$proved` clone gets the identical
//!   rewrite ([`ThinPlan::thin_clone`]);
//! * a choice no exported or extern signature, container, box, view, runtime value or secret
//!   reaches, with a single variant ever constructed, becomes a tag-free record ([`erase`]).
//!
//! **Certificates** stay exact: every rewritten function with a body certificate is re-anchored
//! on its new executable site order ([`track`]), and loses it when anything fails to re-align.
//! [`link_proved_thin`] verifies the linked result and relinks the untouched module otherwise.

mod erase;
mod locals;
mod proved;
mod rewrite;
mod track;

#[cfg(test)]
mod tests;

pub use proved::{ProvedVariant, ensures_variant};

use crate::elide::{BodyCert, CloneLowering, Elided, ProofLink, link_proved};
use locals::{local_facts, vt_callees};
use crate::mir::{MirChoiceOrigin, MirError, MirExpr, MirExprKind, MirFnOrigin, MirFunction, MirLinkage, MirModule, MirPattern, MirStmt, MirType, verify_mir_native};
use std::collections::{BTreeMap, BTreeSet};

/// Rounds of the single-variant fixpoint (bounded: a deeper call chain just proves less).
const MAX_ROUNDS: usize = 8;

/// Deepest aggregate nesting [`vt_plain`] follows before giving up (fail-closed).
const MAX_DEPTH: u32 = 32;

/// What variant thinning did to one module (empty when it changed nothing or was reverted).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct VariantThin {
    /// Every function shown to return a single variant, with that variant's name.
    pub single: BTreeMap<String, String>,
    /// Internal functions whose `Result` / `Option` return was unboxed to the bare payload.
    pub unboxed: Vec<String>,
    /// `match` arms proved unreachable (removed, or replaced by one trap).
    pub dead_arms: usize,
    /// `return`s of a variant a proved function never returns (replaced by one trap).
    pub dead_returns: usize,
    /// Internal choices with one surviving variant, erased to tag-free records.
    pub erased: Vec<String>,
    /// Why nothing (or less) was thinned.
    pub notes: Vec<String>,
}

impl VariantThin {
    fn note(note: String) -> Self {
        Self { notes: vec![note], ..Self::default() }
    }

    /// `true` when the module was rewritten.
    #[must_use]
    pub fn changed(&self) -> bool {
        !self.unboxed.is_empty() || self.dead_arms + self.dead_returns > 0 || !self.erased.is_empty()
    }

    /// One `variant-thin:` report line per change and note.
    #[must_use]
    pub fn lines(&self) -> Vec<String> {
        let mut out: Vec<String> = self.unboxed.iter().map(|f| {
            let v = self.single.get(f).map_or("?", String::as_str);
            format!("variant-thin: `{f}` always returns `{v}`: unboxed to its payload")
        }).collect();
        if self.dead_arms + self.dead_returns > 0 {
            out.push(format!("variant-thin: {} dead arm(s), {} dead return(s) pruned", self.dead_arms, self.dead_returns));
        }
        out.extend(self.erased.iter().map(|c| format!("variant-thin: choice `{c}` erased to a tag-free record")));
        out.extend(self.notes.iter().map(|n| format!("variant-thin: {n}")));
        out
    }
}

/// How a single-variant function or local is unboxed: its choice, the live tag, and that
/// variant's one payload field and type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Unbox {
    pub choice: String,
    pub tag: i64,
    pub field: String,
    pub payload: MirType,
}

/// The module-wide facts every rewrite reads (kept on [`Elided::thin`] so `link_proved` gives
/// each `f$proved` clone exactly its original's rewrite).
#[derive(Debug, Clone, Default)]
pub struct ThinPlan {
    /// Single-variant functions and their live tag.
    pub(super) only: BTreeMap<String, i64>,
    /// The subset whose variant a certified `ensures` proves.
    pub(super) proved: BTreeSet<String>,
    /// Unboxed internal functions.
    pub(super) unbox: BTreeMap<String, Unbox>,
    /// Functions never rewritten (secret scrubs).
    pub(super) frozen: BTreeSet<String>,
}

impl ThinPlan {
    // @sace-calls rewrite_fn
    /// Give `clone` (the `requires`-free clone of `original`, cut from another lowering) the
    /// rewrite `original` got; `false` (the clone must not be added) when it does not apply.
    pub fn thin_clone(&self, mir: &MirModule, original: &str, clone: &mut MirFunction) -> bool {
        if self.frozen.contains(original) {
            return true;
        }
        let mut tr = track::Tracker::for_fn(clone);
        let ok = rewrite::rewrite_fn(clone, original, &rewrite::Facts { m: mir, plan: self }, &mut tr).is_ok();
        tr.finish(clone);
        ok
    }
}

// @sace-calls revert
// @sace-calls note
// @sace-calls changed
// @sace-calls link_proved
// @sace-calls thin_module
/// [`link_proved`] after Wave 4A variant thinning of `mir` (a backend's executable `SAL-MIR`,
/// lowered from `el.module`): returns the link and what thinning did. Fail-closed: a module that
/// does not verify before thinning is linked untouched, and a thinned module that does not verify
/// once linked is discarded and the untouched one is linked instead.
///
/// # Errors
///
/// Returns [`MirError`] when [`link_proved`] fails.
pub fn link_proved_thin(mir: &mut MirModule, el: &mut Elided, entries: Option<&[&str]>, lowering: &mut dyn CloneLowering) -> Result<(ProofLink, VariantThin), MirError> {
    if let Err(e) = verify_mir_native(mir) {
        return Ok((link_proved(mir, el, entries, lowering)?, VariantThin::note(format!("skipped: the module does not verify before thinning ({e})"))));
    }
    let saved = (mir.clone(), el.certs.clone());
    let mut thin = VariantThin::default();
    if let Err(e) = thin_module(mir, el, &mut thin) {
        revert(mir, el, saved);
        return Ok((link_proved(mir, el, entries, lowering)?, VariantThin::note(format!("reverted: {e}"))));
    }
    if !thin.changed() {
        revert(mir, el, saved);
        return Ok((link_proved(mir, el, entries, lowering)?, thin));
    }
    let link = link_proved(mir, el, entries, lowering)?;
    match verify_mir_native(mir) {
        Ok(()) => Ok((link, thin)),
        Err(e) => {
            revert(mir, el, saved);
            Ok((link_proved(mir, el, entries, lowering)?, VariantThin::note(format!("reverted: the thinned module does not verify ({e})"))))
        }
    }
}

/// Restore the module and certificates saved before thinning, with no plan for the clones.
fn revert(mir: &mut MirModule, el: &mut Elided, saved: (MirModule, BTreeMap<String, BodyCert>)) {
    (*mir, el.certs) = saved;
    el.thin = None;
}

// @sace-calls single_variant_fns
// @sace-calls unboxable
// @sace-calls rewrite_fn
// @sace-calls tracked
// @sace-calls erase_choices
/// Every rewrite of the module docs, recording the plan on `el` for the clones.
fn thin_module(mir: &mut MirModule, el: &mut Elided, out: &mut VariantThin) -> Result<(), String> {
    let frozen: BTreeSet<String> = mir.functions.iter().filter(|f| mir.scrubs.fns.contains_key(&f.name) || matches!(f.origin, MirFnOrigin::ProvedClone { .. })).map(|f| f.name.clone()).collect();
    let (only, proved) = single_variant_fns(mir, el);
    let unbox = unboxable(mir, &only, &proved, &frozen);
    for f in &mir.functions {
        if let (Some(&t), MirType::Choice(c)) = (only.get(&f.name), &f.ret)
            && let Some(v) = mir.choices.get(c).and_then(|ch| ch.variants.iter().find(|v| v.tag == t))
        {
            let name = v.name.strip_prefix(c.as_str()).and_then(|n| n.strip_prefix("__")).unwrap_or(&v.name);
            out.single.insert(f.name.clone(), name.to_string());
        }
    }
    out.unboxed = unbox.keys().cloned().collect();
    let plan = ThinPlan { only, proved, unbox, frozen };
    let mut fns = std::mem::take(&mut mir.functions);
    let facts = rewrite::Facts { m: mir, plan: &plan };
    for f in fns.iter_mut().filter(|f| !plan.frozen.contains(&f.name)) {
        let name = f.name.clone();
        let edits = track::tracked(f, &mut el.certs, |f, tr| rewrite::rewrite_fn(f, &name, &facts, tr))?;
        out.dead_arms += edits.dead_arms;
        out.dead_returns += edits.dead_returns;
    }
    mir.functions = fns;
    // A `requires`-free clone is cut from another lowering, which still spells every choice.
    if el.unchecked.is_none() {
        out.erased = erase::erase_choices(mir, &mut el.certs)?;
    }
    el.thin = Some(plan);
    Ok(())
}

// @sace-calls names
// @sace-calls origin
/// Functions that always return one variant (proved, then the bounded syntactic fixpoint), with
/// the subset a certified `ensures` proves.
// @sace-calls returns_single
fn single_variant_fns(m: &MirModule, el: &Elided) -> (BTreeMap<String, i64>, BTreeSet<String>) {
    let mut only = BTreeMap::new();
    for f in &m.functions {
        let Some(v) = el.variants.get(&f.name) else { continue };
        if let MirType::Choice(c) = &f.ret
            && let Some(ch) = m.choices.get(c).filter(|ch| ch.origin == v.origin())
            && let Some(var) = ch.variants.iter().find(|x| v.names(c, &x.name))
        {
            only.insert(f.name.clone(), var.tag);
        }
    }
    let proved = only.keys().cloned().collect();
    for _ in 0..MAX_ROUNDS {
        let found: Vec<(String, i64)> = m.functions.iter()
            .filter(|f| matches!(f.ret, MirType::Choice(_)) && !only.contains_key(&f.name))
            .filter_map(|f| returns_single(f, m, &only).map(|t| (f.name.clone(), t)))
            .collect();
        if found.is_empty() {
            break;
        }
        only.extend(found);
    }
    (only, proved)
}

// @sace-calls local_facts
// @sace-calls live_returns
// @sace-calls known_tag
/// The one tag every reachable `return` of `f` has, if any.
fn returns_single(f: &MirFunction, m: &MirModule, only: &BTreeMap<String, i64>) -> Option<i64> {
    let locals = local_facts(f, m, only, &BTreeMap::new());
    let mut rets = Vec::new();
    live_returns(&f.body, only, &locals.known, &mut rets);
    let mut tags = rets.iter().map(|r| r.and_then(|e| known_tag(e, only, &locals.known)));
    let first = tags.next()??;
    tags.all(|t| t == Some(first)).then_some(first)
}

// @sace-calls variant_unbox
// @sace-calls returns_unboxable
// @sace-calls vt_callees
/// The unboxed functions: internal single-variant candidates (never called by a frozen function)
/// whose every reachable return stays unboxable given the others (a greatest fixpoint).
fn unboxable(m: &MirModule, only: &BTreeMap<String, i64>, proved: &BTreeSet<String>, frozen: &BTreeSet<String>) -> BTreeMap<String, Unbox> {
    let mut pinned = BTreeSet::new();
    for f in m.functions.iter().filter(|f| frozen.contains(&f.name)) {
        vt_callees(&f.body, &mut pinned);
    }
    let mut cand: BTreeMap<String, Unbox> = m.functions.iter().filter_map(|f| {
        let &tag = only.get(&f.name)?;
        let MirType::Choice(c) = &f.ret else { return None };
        let eligible = f.linkage == MirLinkage::Internal && !frozen.contains(&f.name) && !pinned.contains(f.name.as_str()) && matches!(f.origin, MirFnOrigin::User | MirFnOrigin::Synth);
        eligible.then(|| variant_unbox(m, c, tag)).flatten().map(|u| (f.name.clone(), u))
    }).collect();
    for _ in 0..=m.functions.len() {
        let drop: Vec<String> = m.functions.iter()
            .filter(|f| cand.get(&f.name).is_some_and(|u| !returns_unboxable(f, m, only, proved, &cand, u)))
            .map(|f| f.name.clone())
            .collect();
        if drop.is_empty() {
            break;
        }
        for name in drop {
            cand.remove(&name);
        }
    }
    cand
}

// @sace-calls local_facts
// @sace-calls live_returns
// @sace-calls vt_inert
/// `true` when every reachable `return` of `f` (unboxed as `u`) can drop its wrapper (a proved-dead
/// variant only with an inert payload: [`rewrite::vt_inert`]).
fn returns_unboxable(f: &MirFunction, m: &MirModule, only: &BTreeMap<String, i64>, proved: &BTreeSet<String>, cand: &BTreeMap<String, Unbox>, u: &Unbox) -> bool {
    let locals = local_facts(f, m, only, cand);
    let mut rets = Vec::new();
    live_returns(&f.body, only, &locals.known, &mut rets);
    let same = |g: Option<&Unbox>| g.is_some_and(|g| g.choice == u.choice && g.tag == u.tag);
    !rets.is_empty() && rets.iter().all(|r| match r.map(|e| &e.kind) {
        Some(MirExprKind::Variant { tag, fields, .. }) => (*tag == u.tag && fields.len() == 1) || (*tag != u.tag && proved.contains(&f.name) && r.is_some_and(rewrite::vt_inert)),
        Some(MirExprKind::Call { callee, .. }) => same(cand.get(callee)),
        Some(MirExprKind::Local(x)) => same(locals.unbox.get(x)),
        _ => false,
    })
}

// @sace-calls vt_plain
/// The unboxing of variant `tag` of `choice`: a plain built-in `Result` / `Option` whose variant
/// carries exactly one plain, non-`Unit` payload.
pub(super) fn variant_unbox(m: &MirModule, choice: &str, tag: i64) -> Option<Unbox> {
    let c = m.choices.get(choice).filter(|c| matches!(c.origin, MirChoiceOrigin::Result | MirChoiceOrigin::Option))?;
    if !vt_plain(m, &MirType::Choice(choice.to_string()), 0) {
        return None;
    }
    let [field] = c.variants.iter().find(|v| v.tag == tag)?.fields.as_slice() else { return None };
    (field.ty != MirType::Unit).then(|| Unbox { choice: choice.to_string(), tag, field: field.name.clone(), payload: field.ty.clone() })
}

/// `true` for plain data: scalars, `Unit`, and fixed arrays, records and choices of plain data.
pub(super) fn vt_plain(m: &MirModule, ty: &MirType, depth: u32) -> bool {
    if depth > MAX_DEPTH {
        return false;
    }
    match ty {
        MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool | MirType::Unit => true,
        MirType::Array(elem, _) => vt_plain(m, elem, depth + 1),
        MirType::Record(n) => m.records.get(n).is_some_and(|r| r.fields.iter().all(|f| vt_plain(m, &f.ty, depth + 1))),
        MirType::Choice(n) => m.choices.get(n).is_some_and(|c| c.variants.iter().all(|v| v.fields.iter().all(|f| vt_plain(m, &f.ty, depth + 1)))),
        _ => false,
    }
}

/// The tag `e` is known to have: a variant literal, a call of a single-variant function, or a
/// local recorded in `known`.
pub(super) fn known_tag(e: &MirExpr, only: &BTreeMap<String, i64>, known: &BTreeMap<String, i64>) -> Option<i64> {
    match &e.kind {
        MirExprKind::Variant { tag, .. } => Some(*tag),
        MirExprKind::Call { callee, .. } => only.get(callee).copied(),
        MirExprKind::Local(x) => known.get(x).copied(),
        _ => None,
    }
}

/// `true` when control never leaves the end of `body` (its last statement is a `return`,
/// `break`, `continue`, or an unconditional trap, a `marker` trap included).
pub(super) fn vt_ends(body: &[MirStmt], marker: &str) -> bool {
    match body.last() {
        Some(MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue) => true,
        Some(MirStmt::TrapIf { cond, .. }) => match &cond.kind {
            MirExprKind::Bool(b) => *b,
            MirExprKind::Local(n) => n == marker,
            _ => false,
        },
        _ => false,
    }
}

/// The first arm that matches tag `t` (later arms never run for it).
pub(super) fn live_arm(arms: &[crate::mir::MirArm], t: i64) -> Option<usize> {
    arms.iter().position(|a| matches!(a.pattern, MirPattern::Wildcard) || matches!(a.pattern, MirPattern::Variant { tag, .. } if tag == t))
}

// @sace-calls known_tag
// @sace-calls live_arm
/// Every `return` of `stmts` outside dead `match` arms, in order.
fn live_returns<'a>(stmts: &'a [MirStmt], only: &BTreeMap<String, i64>, known: &BTreeMap<String, i64>, out: &mut Vec<Option<&'a MirExpr>>) {
    for s in stmts {
        match s {
            MirStmt::Return(v) => out.push(v.as_ref()),
            MirStmt::If { then_body, else_body, .. } => {
                live_returns(then_body, only, known, out);
                live_returns(else_body, only, known, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => live_returns(body, only, known, out),
            MirStmt::Match { scrutinee, arms } => match known_tag(scrutinee, only, known) {
                Some(t) => {
                    if let Some(arm) = live_arm(arms, t).and_then(|k| arms.get(k)) {
                        live_returns(&arm.body, only, known, out);
                    }
                }
                None => arms.iter().for_each(|a| live_returns(&a.body, only, known, out)),
            },
            _ => {}
        }
    }
}

//! Wave 4B stack promotion: bounded-length escape analysis that moves non-escaping heap locals
//! onto the stack.
//!
//! [`promote_stack_locals`] runs only in optimizing pipelines (LLVM `--release` / `--size`, WASM
//! `--release` / `--size` / `--proofs`), never in `sal check`, `sal run`, `sal test` or a plain
//! Cranelift build, so the dev loop pays nothing for it. It is fail-closed and bounded:
//!
//! * an `Own<T>` local whose `T` is plain fixed-size data (scalars, and records / choices /
//!   arrays of them) and which is only boxed, unboxed, moved / copied between such locals and
//!   dropped becomes a plain stack `T` (see below): `OwnNew`, `Unbox`, `DeepClone` and
//!   `Drop` disappear;
//! * a `List<T>` (single-word scalar `T`) or `Bytes` local built by at most
//!   [`MAX_PROMO_ELEMS`] straight-line pushes and otherwise only read, measured or overwritten
//!   in place becomes a stack `Array<T, N>` whose length is known at every program point
//!   ([`stack_promo_list`]);
//! * anything else (a return, a store into another value or container, a call argument, an
//!   `edit` place, a push in a loop or branch, a secret, a module that observes its own
//!   allocations through `sal_rt_live_*`) keeps the heap value untouched;
//! * a `--proofs` function with a body certificate is skipped whole
//!   ([`promote_stack_locals_except`]) so its certified check elisions stay aligned.
//!
//! Every rewritten module is re-verified ([`verify_mir`]); a failure restores every rewritten
//! function, so the pass can only ever drop heap traffic, never change what a program computes.
//! A module whose every heap value is promoted calls no heap builtin at all, so the WASM
//! backend's lazy heap registry emits no heap runtime and LLVM declares no `sal_rt_own_*`,
//! `sal_rt_list_*` or `sal_rt_bytes_*` symbol.
//!
//! ## `Own<T>` groups
//!
//! A local `b: Own<T>` (plain `T`, see [`is_plain`]) is a *candidate* when every one of
//! its definitions is a `let` of that same type and no parameter, `for` variable or `match`
//! binding shares its name. Lowering moves boxes through `$mv` / `$new` temporaries and copies
//! them with `DeepClone`, so candidates are linked into groups by those moves; a group is
//! promoted only when no member ever escapes. The only non-escaping occurrences are:
//!
//! * `let b = own(e)` / `b = own(e)`, `let b = Zero` / `b = Zero` (a moved-from reset);
//! * `let b = c` / `b = c` and `let b = DeepClone(c)` / `b = DeepClone(c)` for a candidate `c`
//!   (which links `b` and `c`);
//! * `unbox(b)` (peek or take) and `Drop(b)`.
//!
//! Any other use (a return, a call argument or `edit` place, a field of a record / variant /
//! array, a container element, a field place, a runtime argument) marks the whole group as
//! escaping. Promotion retypes the group's locals to `T`, replaces `own(e)` by `e`, `unbox(b)`
//! and `DeepClone(b)` by `b`, and deletes every `Drop(b)` (plain data owns nothing to free).

mod stack_promo_list;

use crate::mir::refs::{expr_children, expr_children_mut, stmt_parts, stmt_parts_mut};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType, verify_mir};
use std::collections::{BTreeMap, BTreeSet};

/// Largest element count of a promoted `List` / `Bytes` stack buffer.
pub const MAX_PROMO_ELEMS: usize = 64;

/// Deepest record / choice / array nesting a promoted `Own<T>` payload may have.
const MAX_PLAIN_DEPTH: u32 = 8;

/// What [`promote_stack_locals`] rewrote, as `"<fn>::<local>"` names.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PromoReport {
    /// `Own<T>` locals now stored as plain stack `T` values.
    pub own: Vec<String>,
    /// `List` / `Bytes` locals now stored as stack `Array<T, N>` buffers.
    pub buffers: Vec<String>,
    /// The rewritten module failed verification and every rewrite was undone.
    pub rolled_back: bool,
}

// @sace-calls promote_stack_locals_except
/// Promote every provably non-escaping, bounded heap local of `mir` onto the stack (see the
/// module docs). Functions binding or returning a secret are never touched.
pub fn promote_stack_locals(mir: &mut MirModule) -> PromoReport {
    promote_stack_locals_except(mir, &BTreeSet::new())
}

// @sace-calls plan_own
// @sace-calls plan_buffers
// @sace-calls apply_own
// @sace-calls apply_buffers
// @sace-calls observes_allocations
/// [`promote_stack_locals`], leaving every function named in `skip` exactly as lowered.
///
/// `--proofs` builds skip each function carrying a body certificate (`Elided::certs`): the
/// pass runs before `link_proved_thin`, and turning its `sal_rt_list_*` / `sal_rt_bytes_*`
/// calls into `ArrayGet` / `ArraySet` would change the `obligation_site_nodes` the certificate
/// aligns against, silently dropping every certified body-check elision of that function.
pub fn promote_stack_locals_except(mir: &mut MirModule, skip: &BTreeSet<String>) -> PromoReport {
    let mut report = PromoReport::default();
    if observes_allocations(mir) {
        return report;
    }
    let mut plans = Vec::new();
    for (idx, f) in mir.functions.iter().enumerate() {
        if mir.scrubs.fns.contains_key(&f.name) || skip.contains(&f.name) {
            continue;
        }
        let own = plan_own(mir, f);
        let buffers = stack_promo_list::plan_buffers(f);
        if !own.is_empty() || !buffers.is_empty() {
            plans.push((idx, own, buffers));
        }
    }
    let mut saved: Vec<(usize, MirFunction)> = Vec::with_capacity(plans.len());
    for (idx, own, buffers) in plans {
        let Some(f) = mir.functions.get_mut(idx) else { continue };
        saved.push((idx, f.clone()));
        report.own.extend(own.keys().map(|l| format!("{}::{l}", f.name)));
        report.buffers.extend(buffers.iter().map(|b| format!("{}::{}", f.name, b.name)));
        apply_own(f, &own);
        stack_promo_list::apply_buffers(f, &buffers);
    }
    if !saved.is_empty() && verify_mir(mir).is_err() {
        for (idx, f) in saved {
            if let Some(slot) = mir.functions.get_mut(idx) {
                *slot = f;
            }
        }
        report = PromoReport { rolled_back: true, ..PromoReport::default() };
    }
    report
}

/// `true` when the module declares a `sal_rt_live_*` allocation counter: promoting would change
/// what it observes, so such a module keeps every heap value.
fn observes_allocations(mir: &MirModule) -> bool {
    mir.externs.iter().any(|e| e.name.starts_with("sal_rt_live_"))
}

/// `true` for small fixed-size data (at most 512 bytes) owning no heap value, runtime handle
/// or secret: what a promoted `Own<T>` may hold without risking WebAssembly's 64 KiB stack.
fn is_plain(mir: &MirModule, ty: &MirType, depth: u32) -> bool {
    if depth > MAX_PLAIN_DEPTH || crate::mir::secret_scrub::type_holds_secret(mir, ty) {
        return false;
    }
    if depth == 0 && mir.size_of(ty) > 512 {
        return false;
    }
    match ty {
        MirType::Int(_) | MirType::Float32 | MirType::Float64 | MirType::Bool => true,
        MirType::Array(elem, len) => *len > 0 && is_plain(mir, elem, depth + 1),
        MirType::Record(name) => mir.records.get(name).is_some_and(|r| r.fields.iter().all(|f| is_plain(mir, &f.ty, depth + 1))),
        MirType::Choice(name) => mir
            .choices
            .get(name)
            .is_some_and(|c| c.variants.iter().all(|v| v.fields.iter().all(|f| is_plain(mir, &f.ty, depth + 1)))),
        _ => false,
    }
}

/// Most move / copy links one function may carry before the pass gives up on it.
const MAX_LINKS: usize = 4096;

/// Candidate scan of one function.
struct OwnScan<'m> {
    mir: &'m MirModule,
    /// Candidate local -> boxed payload type `T`.
    cands: BTreeMap<String, MirType>,
    escaped: BTreeSet<String>,
    links: Vec<(String, String)>,
}

// @sace-calls collect_defs
// @sace-calls scan_body
/// Promotable `Own<T>` locals of `f` with their payload types (empty when none or over the
/// 2 KiB per-function promoted-stack budget).
fn plan_own(mir: &MirModule, f: &MirFunction) -> BTreeMap<String, MirType> {
    let mut scan = OwnScan { mir, cands: BTreeMap::new(), escaped: BTreeSet::new(), links: Vec::new() };
    scan.escaped.extend(f.params.iter().map(|p| p.name.clone()));
    scan.collect_defs(&f.body);
    if scan.cands.is_empty() {
        return BTreeMap::new();
    }
    scan.scan_body(&f.body);
    if scan.links.len() > MAX_LINKS {
        return BTreeMap::new();
    }
    // Escape spreads through every move / copy link (bounded: each round marks a new local).
    let mut changed = true;
    while changed {
        changed = false;
        for (a, b) in &scan.links {
            if scan.escaped.contains(a) != scan.escaped.contains(b) {
                scan.escaped.insert(a.clone());
                scan.escaped.insert(b.clone());
                changed = true;
            }
        }
    }
    let escaped = scan.escaped;
    let kept: BTreeMap<String, MirType> = scan.cands.into_iter().filter(|(name, _)| !escaped.contains(name)).collect();
    let total = kept.values().try_fold(0_u64, |acc, t| acc.checked_add(u64::from(mir.size_of(t))));
    if total.is_none_or(|bytes| bytes > 2048) {
        return BTreeMap::new();
    }
    kept
}

impl OwnScan<'_> {
    // @sace-calls is_plain
    // @sace-calls stmt_parts
    /// Record candidate definitions; a name also bound as anything else never qualifies.
    fn collect_defs(&mut self, body: &[MirStmt]) {
        for stmt in body {
            match stmt {
                MirStmt::Let { name, ty: MirType::Own(t), .. } if is_plain(self.mir, t, 0) => {
                    if self.cands.get(name).is_some_and(|prev| prev != &**t) {
                        self.escaped.insert(name.clone());
                    }
                    self.cands.entry(name.clone()).or_insert_with(|| (**t).clone());
                }
                MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => {
                    self.escaped.insert(name.clone());
                }
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            self.escaped.extend(bindings.iter().map(|b| b.local.clone()));
                        }
                    }
                }
                _ => {}
            }
            for nested in stmt_parts(stmt).1 {
                self.collect_defs(nested);
            }
        }
    }

        // @sace-calls stmt_parts
    // @sace-calls scan_value
    // @sace-calls scan_expr
    fn scan_body(&mut self, body: &[MirStmt]) {
        for stmt in body {
            match stmt {
                MirStmt::Let { name, value, .. } if self.cands.contains_key(name) => self.scan_value(name, value),
                MirStmt::Assign { place, value } if self.cands.contains_key(&place.local) => {
                    if place.fields.is_empty() {
                        self.scan_value(&place.local, value);
                    } else {
                        self.escaped.insert(place.local.clone());
                        self.scan_expr(value);
                    }
                }
                MirStmt::Drop(place) if self.cands.contains_key(&place.local) => {
                    if !place.fields.is_empty() {
                        self.escaped.insert(place.local.clone());
                    }
                }
                MirStmt::ArraySet { place, index, value } => {
                    self.escaped.insert(place.local.clone());
                    self.scan_expr(index);
                    self.scan_expr(value);
                }
                _ => {
                    for e in stmt_parts(stmt).0 {
                        self.scan_expr(e);
                    }
                }
            }
            for nested in stmt_parts(stmt).1 {
                self.scan_body(nested);
            }
        }
    }

    /// The value stored into candidate `dst`.
    fn scan_value(&mut self, dst: &str, value: &MirExpr) {
        let src = match &value.kind {
            MirExprKind::Local(src) => Some(src),
            MirExprKind::DeepClone(inner) => match &inner.kind {
                MirExprKind::Local(src) => Some(src),
                _ => None,
            },
            _ => None,
        };
        match (&value.kind, src) {
            (MirExprKind::OwnNew(inner), _) => self.scan_expr(inner),
            (MirExprKind::Zero, _) => {}
            (_, Some(src)) if self.cands.contains_key(src) => self.links.push((dst.to_string(), src.clone())),
            _ => {
                self.escaped.insert(dst.to_string());
                self.scan_expr(value);
            }
        }
    }

    /// Any other expression: only `unbox(b)` may name a candidate.
    fn scan_expr(&mut self, e: &MirExpr) {
        match &e.kind {
            MirExprKind::Unbox { boxed, .. } if matches!(&boxed.kind, MirExprKind::Local(b) if self.cands.contains_key(b)) => {}
            MirExprKind::Local(name) => {
                self.escaped.insert(name.clone());
            }
            MirExprKind::Call { args, .. } => {
                for arg in args {
                    match arg {
                        MirArg::Value(v) => self.scan_expr(v),
                        MirArg::Place(p) => {
                            self.escaped.insert(p.local.clone());
                        }
                    }
                }
            }
            _ => {
                for child in expr_children(e) {
                    self.scan_expr(child);
                }
            }
        }
    }
}

// @sace-calls promote_body
/// Rewrite the `own` locals of `f` (from [`plan_own`]) into plain stack values.
fn apply_own(f: &mut MirFunction, own: &BTreeMap<String, MirType>) {
    if !own.is_empty() {
        promote_body(&mut f.body, own);
    }
}

// @sace-calls stmt_parts_mut
// @sace-calls retype_value
// @sace-calls unbox_promoted
fn promote_body(body: &mut Vec<MirStmt>, own: &BTreeMap<String, MirType>) {
    body.retain(|s| !matches!(s, MirStmt::Drop(p) if own.contains_key(&p.local)));
    for stmt in body.iter_mut() {
        match stmt {
            MirStmt::Let { name, ty, value } if own.contains_key(name.as_str()) => {
                if let Some(t) = own.get(name.as_str()) {
                    ty.clone_from(t);
                    retype_value(value, t);
                }
            }
            MirStmt::Assign { place, value } if own.contains_key(&place.local) => {
                if let Some(t) = own.get(&place.local) {
                    place.ty.clone_from(t);
                    retype_value(value, t);
                }
            }
            _ => {}
        }
        let (exprs, bodies) = stmt_parts_mut(stmt);
        for e in exprs {
            unbox_promoted(e, own);
        }
        for nested in bodies {
            promote_body(nested, own);
        }
    }
}

/// A value stored into a promoted local: `own(e)` -> `e`; a reset, move or copy -> retyped.
fn retype_value(value: &mut MirExpr, t: &MirType) {
    match &mut value.kind {
        MirExprKind::OwnNew(inner) => *value = std::mem::replace(&mut **inner, MirExpr::new(MirType::Unit, MirExprKind::Zero)),
        MirExprKind::DeepClone(inner) => *value = MirExpr::new(t.clone(), std::mem::replace(&mut inner.kind, MirExprKind::Zero)),
        _ => value.ty.clone_from(t),
    }
}

/// `unbox(b)` of a promoted `b` -> `b` (of the unboxed type).
fn unbox_promoted(e: &mut MirExpr, own: &BTreeMap<String, MirType>) {
    if let MirExprKind::Unbox { boxed, .. } = &e.kind
        && let MirExprKind::Local(b) = &boxed.kind
        && own.contains_key(b)
    {
        e.kind = MirExprKind::Local(b.clone());
        return;
    }
    for child in expr_children_mut(e) {
        unbox_promoted(child, own);
    }
}

//! Wave 4B-2: proved-`Exclusive` copy-on-write `Own<T>` boxes (design:
//! `docs/design/PRE_BOOTSTRAP_EXECUTION_PLAN.md`, Wave 4B).
//!
//! A consuming `unbox(take b)` whose box has child links first calls `sal_rt_own_make_unique`,
//! so a box shared by an `O(1)` clone (`rc > 1`) is copied before its children are detached.
//! That call is the identity on an `rc == 1` box. [`certify_exclusive_boxes`] proves, inside
//! one function, which `Own` locals always hold such an `Exclusive` box when they are consumed,
//! and records them in [`MirModule::excl_cow`]; the LLVM and WebAssembly backends then detach
//! the children in place and never emit the `make_unique` call for those sites.
//!
//! The analysis is a single forward pass over structured MIR with a set of `Exclusive` locals:
//!
//! * `own(v)` assigned to a whole `Own` local makes it `Exclusive` (a fresh box has `rc == 1`);
//! * a move `dst = src` (the lowered `$mv = b; b = Zero` pattern, or a single-use `Let` temp)
//!   hands `src`'s state to `dst`; every other `Own` value (parameters, call results, fields,
//!   detached children, deep clones, `Zero`) is not `Exclusive`;
//! * any mention of a local other than a peeking `unbox(b)` (a deep clone, a call argument or
//!   `edit` place, a field or container store, a return, a drop) ends its `Exclusive` state;
//! * `If` / `Match` keep only what every branch keeps, and locals defined inside a branch are
//!   dropped at the join (shadowing never leaks); a loop forgets every local its body or
//!   condition mentions before the body runs, so no back edge can carry an alias (no fixpoint);
//! * a take is certified only when its local is `Exclusive` before the statement and is
//!   mentioned exactly once in it, and a local is recorded only when *every* take of that name
//!   in the function is certified.
//!
//! Only `--release`, `--size` and `--proofs` builds run it: `sal check`, `sal run`, `sal test`
//! and plain builds never compute this table, and an empty table changes no emitted code.

use crate::mir::refs::{expr_children, for_each_stmt, stmt_parts};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Per function, the `Own` locals whose every consuming `unbox(take ..)` is proved `rc == 1`.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExclCow {
    fns: BTreeMap<String, BTreeSet<String>>,
}

impl ExclCow {
    /// `true` when `boxed` is a local of `function` certified `Exclusive` at its consuming
    /// `unbox(take ..)`: the backend may skip `sal_rt_own_make_unique` there.
    #[must_use]
    pub fn is_unique(&self, function: &str, boxed: &MirExpr) -> bool {
        let MirExprKind::Local(name) = &boxed.kind else { return false };
        self.fns.get(function).is_some_and(|locals| locals.contains(name))
    }

    /// The certified locals of `function` (sorted).
    #[must_use]
    pub fn locals(&self, function: &str) -> Vec<&str> {
        self.fns.get(function).map(|s| s.iter().map(String::as_str).collect()).unwrap_or_default()
    }

    /// Number of certified locals in the whole module.
    #[must_use]
    pub fn len(&self) -> usize {
        self.fns.values().map(BTreeSet::len).sum()
    }

    /// `true` when no local is certified (every backend keeps every `make_unique`).
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.fns.is_empty()
    }
}

// @sace-calls analyze_module
// @sace-calls len
/// Certify the `Exclusive` `Own` locals of every function of `module` into
/// [`MirModule::excl_cow`] (replacing any previous table); returns how many were certified.
/// Run it last, on the MIR a release / size / proofs backend emits.
pub fn certify_exclusive_boxes(module: &mut MirModule) -> usize {
    module.excl_cow = analyze_module(module);
    module.excl_cow.len()
}

// @sace-calls has_take
// @sace-calls count_mentions
// @sace-calls block
// @sace-calls for_each_stmt
// @sace-calls stmt_parts
/// The [`ExclCow`] table of `module` (without storing it).
#[must_use]
pub fn analyze_module(module: &MirModule) -> ExclCow {
    let fns = module
        .functions
        .iter()
        .filter_map(|f| {
            let mut any = false;
            for_each_stmt(&f.body, &mut |s| any |= stmt_parts(s).0.into_iter().any(has_take));
            if !any {
                return None;
            }
            let mut counts = Counts::new();
            count_mentions(&f.body, &mut counts);
            let temps = counts.into_iter().filter(|(_, (lets, all))| *lets == 1 && *all == 2).map(|(name, _)| name).collect();
            let mut walk = Excl { module: Some(module), temps, takes: BTreeMap::new() };
            walk.block(&f.body, &mut State::new());
            let locals: BTreeSet<String> = walk.takes.into_iter().filter(|(_, (all, ok))| all == ok).map(|(name, _)| name.to_string()).collect();
            (!locals.is_empty()).then(|| (f.name.clone(), locals))
        })
        .collect();
    ExclCow { fns }
}

// @sace-calls has_take
// @sace-calls count_mentions
// @sace-calls block
// @sace-calls for_each_stmt
// @sace-calls stmt_parts
/// The `Own` locals of `f` whose every consuming `unbox(take ..)` is certified `Exclusive`.
#[must_use]
pub fn analyze_function(f: &MirFunction) -> BTreeSet<String> {
    let mut any = false;
    for_each_stmt(&f.body, &mut |s| any |= stmt_parts(s).0.into_iter().any(has_take));
    if !any {
        return BTreeSet::new();
    }
    let mut counts = Counts::new();
    count_mentions(&f.body, &mut counts);
    let temps = counts.into_iter().filter(|(_, (lets, all))| *lets == 1 && *all == 2).map(|(name, _)| name).collect();
    let mut walk = Excl { module: None, temps, takes: BTreeMap::new() };
    walk.block(&f.body, &mut State::new());
    walk.takes.into_iter().filter(|(_, (all, ok))| all == ok).map(|(name, _)| name.to_string()).collect()
}

// @sace-calls expr_children
// @sace-calls has_take
/// `true` if `e` contains a consuming `unbox(take ..)`.
fn has_take(e: &MirExpr) -> bool {
    matches!(e.kind, MirExprKind::Unbox { take: true, .. }) || expr_children(e).into_iter().any(has_take)
}

/// The `Exclusive` locals at a program point.
type State<'f> = BTreeSet<&'f str>;

/// Per local name: `(Let definitions, every mention)`.
type Counts<'f> = BTreeMap<&'f str, (usize, usize)>;

struct Excl<'f> {
    /// Optional module for checking whether a `MirStmt::Match` is exhaustive.
    module: Option<&'f MirModule>,
    /// `Let` temps mentioned exactly twice (their definition and one read): reading one moves it.
    temps: BTreeSet<&'f str>,
    /// Per local name: `(takes, certified takes)`.
    takes: BTreeMap<&'f str, (usize, usize)>,
}

impl<'f> Excl<'f> {
    // @sace-calls stmt
    fn block(&mut self, body: &'f [MirStmt], st: &mut State<'f>) {
        for (i, s) in body.iter().enumerate() {
            self.stmt(s, body.get(i + 1), st);
        }
    }

    // @sace-calls define
    // @sace-calls exprs
    // @sace-calls branches
    // @sace-calls looped
    // @sace-calls pattern_binds
    // @sace-calls stmt_parts
    fn stmt(&mut self, s: &'f MirStmt, next: Option<&'f MirStmt>, st: &mut State<'f>) {
        match s {
            MirStmt::Let { name, ty, value } => self.define(name, ty, value, next, st),
            MirStmt::Assign { place, value } if place.fields.is_empty() => self.define(&place.local, &place.ty, value, next, st),
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } => {
                self.exprs(&stmt_parts(s).0, st);
                st.remove(place.local.as_str());
            }
            MirStmt::Drop(place) => {
                st.remove(place.local.as_str());
            }
            MirStmt::If { cond, then_body, else_body } => {
                self.exprs(&[cond], st);
                self.branches(vec![(then_body.as_slice(), Vec::new()), (else_body.as_slice(), Vec::new())], st);
            }
            MirStmt::Match { scrutinee, arms } => {
                self.exprs(&[scrutinee], st);
                let exhaustive = self.module.map_or_else(
                    || arms.iter().any(|a| matches!(a.pattern, MirPattern::Wildcard)),
                    |m| crate::mir::mir_match_exhaustive(m, &scrutinee.ty, arms),
                );
                let mut list: Vec<(&'f [MirStmt], Vec<&'f str>)> =
                    arms.iter().map(|a| (a.body.as_slice(), pattern_binds(&a.pattern))).collect();
                if !exhaustive {
                    list.push((&[], Vec::new()));
                }
                self.branches(list, st);
            }
            MirStmt::While { cond, body } => self.looped(&[cond], body, st),
            MirStmt::ForRange { var, start, end, body, .. } => {
                self.exprs(&[start, end], st);
                st.remove(var.as_str());
                self.looped(&[], body, st);
            }
            MirStmt::TrapIf { .. } | MirStmt::Expr(_) | MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => {
                self.exprs(&stmt_parts(s).0, st);
            }
        }
    }

    // @sace-calls moves
    // @sace-calls exprs
    /// `name = value` for a whole local of type `ty`.
    fn define(&mut self, name: &'f str, ty: &MirType, value: &'f MirExpr, next: Option<&MirStmt>, st: &mut State<'f>) {
        let own = matches!(ty, MirType::Own(_));
        if let MirExprKind::Local(src) = &value.kind
            && own
            && src != name
            && self.moves(src, next)
        {
            if st.remove(src.as_str()) {
                st.insert(name);
            } else {
                st.remove(name);
            }
            return;
        }
        self.exprs(&[value], st);
        if own && matches!(value.kind, MirExprKind::OwnNew(_)) {
            st.insert(name);
        } else {
            st.remove(name);
        }
    }

    /// Reading `src` (followed by `next`) moves its handle: `src` is zeroed right after, or it
    /// is a single-use `Let` temp.
    fn moves(&self, src: &str, next: Option<&MirStmt>) -> bool {
        self.temps.contains(src)
            || matches!(next, Some(MirStmt::Assign { place, value })
                if place.local == src && place.fields.is_empty() && matches!(value.kind, MirExprKind::Zero))
    }

    // @sace-calls scan
    /// One statement's own expressions: certify their takes, then end the `Exclusive` state of
    /// every local they mention other than by peeking.
    fn exprs(&mut self, es: &[&'f MirExpr], st: &mut State<'f>) {
        let mut occ = BTreeMap::new();
        let mut takes = Vec::new();
        for e in es {
            scan(e, &mut occ, &mut takes);
        }
        for x in takes {
            let ok = st.contains(x) && occ.get(x).is_some_and(|&(n, _)| n == 1);
            let entry = self.takes.entry(x).or_default();
            entry.0 += 1;
            entry.1 += usize::from(ok);
        }
        for (x, (_, kills)) in occ {
            if kills {
                st.remove(x);
            }
        }
    }

    // @sace-calls block
    // @sace-calls defined_in
    /// Branches entered from `st` (each first forgetting its pattern bindings): keep what every
    /// branch keeps, minus every local defined inside one.
    fn branches(&mut self, arms: Vec<(&'f [MirStmt], Vec<&'f str>)>, st: &mut State<'f>) {
        let mut joined: Option<State<'f>> = None;
        let mut defined = BTreeSet::new();
        for (body, binds) in arms {
            let mut arm = st.clone();
            for b in binds {
                arm.remove(b);
                defined.insert(b);
            }
            defined_in(body, &mut defined);
            self.block(body, &mut arm);
            joined = Some(match joined {
                Some(j) => j.intersection(&arm).copied().collect(),
                None => arm,
            });
        }
        if let Some(j) = joined {
            *st = j;
        }
        st.retain(|x| !defined.contains(x));
    }

    // @sace-calls count_mentions
    // @sace-calls expr_mentions
    // @sace-calls exprs
    // @sace-calls block
    /// A loop: every local its body or (re-evaluated) condition mentions is forgotten first.
    fn looped(&mut self, cond: &[&'f MirExpr], body: &'f [MirStmt], st: &mut State<'f>) {
        let mut seen = Counts::new();
        count_mentions(body, &mut seen);
        for e in cond {
            expr_mentions(e, &mut seen);
        }
        st.retain(|x| !seen.contains_key(x));
        self.exprs(cond, st);
        self.block(body, &mut st.clone());
    }
}

// @sace-calls bump
// @sace-calls scan
// @sace-calls expr_children
/// Every local `e` mentions (`(count, kills)`), and the locals it consumes with `unbox(take ..)`.
fn scan<'f>(e: &'f MirExpr, occ: &mut BTreeMap<&'f str, (usize, bool)>, takes: &mut Vec<&'f str>) {
    match &e.kind {
        MirExprKind::Local(x) => bump(occ, x, true),
        MirExprKind::Unbox { boxed, take } => match &boxed.kind {
            MirExprKind::Local(x) => {
                bump(occ, x, *take);
                if *take {
                    takes.push(x);
                }
            }
            _ => scan(boxed, occ, takes),
        },
        MirExprKind::Call { args, .. } => {
            for a in args {
                match a {
                    MirArg::Value(v) => scan(v, occ, takes),
                    MirArg::Place(p) => bump(occ, &p.local, true),
                }
            }
        }
        _ => {
            for c in expr_children(e) {
                scan(c, occ, takes);
            }
        }
    }
}

fn bump<'f>(occ: &mut BTreeMap<&'f str, (usize, bool)>, x: &'f str, kills: bool) {
    let o = occ.entry(x).or_default();
    o.0 += 1;
    o.1 |= kills;
}

/// The locals a match arm binds.
fn pattern_binds(p: &MirPattern) -> Vec<&str> {
    match p {
        MirPattern::Variant { bindings, .. } => bindings.iter().map(|b| b.local.as_str()).collect(),
        MirPattern::Wildcard | MirPattern::Int(_) | MirPattern::Bool(_) => Vec::new(),
    }
}

// @sace-calls pattern_binds
// @sace-calls for_each_stmt
/// Every local `body` defines (`Let`, `for` variables, match bindings), nested bodies included.
fn defined_in<'f>(body: &'f [MirStmt], out: &mut BTreeSet<&'f str>) {
    for_each_stmt(body, &mut |s| match s {
        MirStmt::Let { name, .. } | MirStmt::ForRange { var: name, .. } => {
            out.insert(name.as_str());
        }
        MirStmt::Match { arms, .. } => out.extend(arms.iter().flat_map(|a| pattern_binds(&a.pattern))),
        _ => {}
    });
}

// @sace-calls add
// @sace-calls expr_mentions
// @sace-calls pattern_binds
// @sace-calls stmt_parts
// @sace-calls count_mentions
/// Count every mention of every local in `body` (definitions, places, reads, drops).
fn count_mentions<'f>(body: &'f [MirStmt], counts: &mut Counts<'f>) {
    for s in body {
        match s {
            MirStmt::Let { name, .. } => {
                counts.entry(name).or_default().0 += 1;
                add(counts, name);
            }
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => add(counts, &place.local),
            MirStmt::ForRange { var, .. } => add(counts, var),
            MirStmt::Match { arms, .. } => arms.iter().flat_map(|a| pattern_binds(&a.pattern)).for_each(|b| add(counts, b)),
            _ => {}
        }
        let (exprs, bodies) = stmt_parts(s);
        for e in exprs {
            expr_mentions(e, counts);
        }
        for b in bodies {
            count_mentions(b, counts);
        }
    }
}

// @sace-calls add
// @sace-calls expr_children
// @sace-calls expr_mentions
fn expr_mentions<'f>(e: &'f MirExpr, counts: &mut Counts<'f>) {
    match &e.kind {
        MirExprKind::Local(x) => add(counts, x),
        MirExprKind::Call { args, .. } => args.iter().for_each(|a| {
            if let MirArg::Place(p) = a {
                add(counts, &p.local);
            }
        }),
        _ => {}
    }
    for c in expr_children(e) {
        expr_mentions(c, counts);
    }
}

fn add<'f>(counts: &mut Counts<'f>, x: &'f str) {
    counts.entry(x).or_default().1 += 1;
}

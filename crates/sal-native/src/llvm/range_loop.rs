//! Loop-preheader versioning of `ForRange` accumulators and definite initialization of `$br`
//! branch temporaries.
//!
//! **Versioning.** For `for v in start..end` whose body has no nested loop, an integer local
//! `acc` whose every write (at any depth of `if` / `match`) is `acc ± d1 ± d2 ...` (directly
//! or through `let` temporaries) with every `|di|` bounded, or a reset to a value in a known
//! range, moves by at most `step` (the sum of those bounds) per iteration away from the hull
//! `init` of its entry value and reset values. With at most `n = end_max - start.lo`
//! iterations, `acc` stays within `init ± n * step` at every point of the body. `end_max` is
//! chosen so that `init ± (n + 1) * step` still fits the type, so the body is emitted a second
//! time with these facts, behind a runtime `end <= end_max` guard; any larger `end` (up to
//! `Int::MAX`) runs the original fully-checked loop, which still traps on overflow. The other
//! facts of both copies are the loop's inductive head facts.
//!
//! **Definite initialization.** A `let $br = Zero` store is dead when every path through the
//! rest of its block overwrites the whole local, or leaves the block (`return` / `break` /
//! `continue`), before any read of it. A `match` without a wildcard only counts as covering
//! every path when it lists every `Bool` / choice tag (the emitter then routes the default
//! to `unreachable`), and a loop body may run zero times.

use super::range::{IntRange, RangeCx, RangeEnv, Touch, assigned_locals, range_visit_expr, range_visit_stmts};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirModule, MirPattern, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};
use sal_core::numeric::wide::WideInt;

/// Largest loop body (in statements, recursively) that is duplicated for a fast version.
const MAX_VERSIONED_STMTS: usize = 48;

/// Proved-safe fast version of `for v in start..end`: valid whenever the runtime `end <= end_max`.
pub(super) struct ForFastPlan {
    pub end_max: WideInt,
    pub env: RangeEnv,
}

fn versioned_stmt_count(stmts: &[MirStmt]) -> Option<usize> {
    let mut n = 0usize;
    for stmt in stmts {
        n += 1 + match stmt {
            MirStmt::While { .. } | MirStmt::ForRange { .. } => return None,
            MirStmt::If { then_body, else_body, .. } => versioned_stmt_count(then_body)? + versioned_stmt_count(else_body)?,
            MirStmt::Match { arms, .. } => arms.iter().map(|a| versioned_stmt_count(&a.body)).sum::<Option<usize>>()?,
            _ => 0,
        };
    }
    Some(n)
}

/// A bounded accumulator: `(local, type width, hull of its entry and reset values, max
/// decrease and max increase per iteration)`.
type Accumulator = (String, IntWidth, IntRange, WideInt, WideInt);

/// `(acc, max decrease, max increase)` of a value relative to an earlier value of `acc`.
type Chain = (String, WideInt, WideInt);

// @sace-calls versioned_stmt_count
// @sace-calls assigned_locals
// @sace-calls is_escaped
// @sace-calls bounded_accumulators
// @sace-calls acc_safe_iters
// @sace-calls clamp
/// Plan a guarded fast version of `for var in start..end` (`w` is the induction type, `start`
/// the range of the start bound, `entry` the facts on loop entry, `head` the loop's inductive
/// head facts without `var`); `None` when nothing is gained.
pub(super) fn plan_for_fast_path(
    cx: &RangeCx<'_>,
    var: &str,
    w: IntWidth,
    start: IntRange,
    body: &[MirStmt],
    entry: &RangeEnv,
    head: &RangeEnv,
) -> Option<ForFastPlan> {
    if versioned_stmt_count(body)? > MAX_VERSIONED_STMTS {
        return None;
    }
    let var_max = IntRange::full(w).hi - 1;
    if assigned_locals(body).contains(var) || cx.is_escaped(var) || start.lo > var_max {
        return None;
    }
    let mut head = head.clone();
    head.insert(var.to_string(), IntRange { lo: start.lo, hi: var_max });
    // Accumulators that cannot take even one proved step are left unknown (their adds stay checked).
    let mut accs = bounded_accumulators(cx, body, &head, entry);
    accs.retain(|a| acc_safe_iters(a) >= 1);
    let iters = accs.iter().map(acc_safe_iters).fold(IntRange::full(w).hi - start.lo, WideInt::min);
    if accs.is_empty() || iters < 1 {
        return None;
    }
    let end_max = start.lo + iters;
    let mut env = head;
    env.insert(var.to_string(), IntRange { lo: start.lo, hi: end_max - 1 });
    for (name, aw, init, down, up) in accs {
        let (sink, rise) = (iters.checked_mul(down)?, iters.checked_mul(up)?);
        // The local always holds a value of its type, so the type clamps the drift.
        env.insert(name, IntRange { lo: init.lo - sink, hi: init.hi + rise }.clamp(aw));
    }
    Some(ForFastPlan { end_max, env })
}

/// Iterations `n` after which `[init.lo - (n + 1) * down, init.hi + (n + 1) * up]` still fits.
fn acc_safe_iters((_, aw, init, down, up): &Accumulator) -> WideInt {
    let bounds = IntRange::full(*aw);
    let rise = if *up > 0 { (bounds.hi - init.hi) / up } else { WideInt::MAX };
    let sink = if *down > 0 { (init.lo - bounds.lo) / down } else { WideInt::MAX };
    rise.min(sink) - 1
}

/// Per-local evidence gathered by [`acc_scan`]: `(hull of the entry value and every value
/// written without reference to the local, summed max decrease and max increase of every
/// relative write)`; `None` once some write fits neither form.
type AccEvidence = BTreeMap<String, Option<(IntRange, WideInt, WideInt)>>;

// @sace-calls run
// @sace-calls range_visit_stmts
// @sace-calls assigned_locals
// @sace-calls is_escaped
// @sace-calls fits
// @sace-calls acc_scan
// @sace-calls assigned_writes
/// Bounded accumulators of a loop body, found by abstractly executing it from `head`. An
/// accumulator is an integer local whose every write (anywhere in the body, `if` / `match`
/// arms included) is either `acc ± d1 ± ...` with every `di` bounded, which moves it by at
/// most the sum of those bounds in each direction, or a reset to a value in a known range.
/// Its values then stay within the hull of its entry value and the reset ranges, widened by
/// `n` times the summed bounds after `n` iterations.
fn bounded_accumulators(cx: &RangeCx<'_>, body: &[MirStmt], head: &RangeEnv, entry: &RangeEnv) -> Vec<Accumulator> {
    let mut whole_only: BTreeMap<String, bool> = BTreeMap::new();
    range_visit_stmts(body, &mut |t| {
        if let Touch::Write(p) = t {
            let ok = whole_only.entry(p.local.clone()).or_insert(true);
            *ok &= p.fields.is_empty() && matches!(p.ty, MirType::Int(_));
        }
    });
    let mut evidence: AccEvidence = whole_only
        .iter()
        .filter(|&(name, &whole)| whole && !cx.is_escaped(name))
        .filter_map(|(name, _)| entry.get(name).map(|init| (name.clone(), Some((*init, WideInt::ZERO, WideInt::ZERO)))))
        .collect();
    let candidates: BTreeSet<String> = evidence.keys().cloned().collect();
    let assigned = assigned_locals(body);
    let scan = AccScan {
        cx,
        candidate: &|name: &str| candidates.contains(name),
        chainable: &|name: &str| !assigned.contains(name) && !cx.is_escaped(name),
    };
    scan.run(body, &mut head.clone(), &mut BTreeMap::new(), &mut evidence);
    let tys: BTreeMap<String, IntWidth> = assigned_writes(body);
    evidence
        .into_iter()
        .filter_map(|(name, ev)| {
            let (hull, down, up) = ev?;
            let aw = *tys.get(&name)?;
            ((down > 0 || up > 0) && hull.fits(aw)).then_some((name, aw, hull, down, up))
        })
        .collect()
}

// @sace-calls range_visit_stmts
/// The integer type of every whole-local assignment target in `body`.
fn assigned_writes(body: &[MirStmt]) -> BTreeMap<String, IntWidth> {
    let mut out = BTreeMap::new();
    range_visit_stmts(body, &mut |t| {
        if let Touch::Write(p) = t
            && let MirType::Int(w) = p.ty
        {
            out.insert(p.local.clone(), w);
        }
    });
    out
}

/// The accumulator scan of one loop body: `candidate` locals may accumulate, and only
/// `chainable` `let` temporaries (never written after their `let`) carry a [`Chain`].
struct AccScan<'s, 'a> {
    cx: &'s RangeCx<'a>,
    candidate: &'s dyn Fn(&str) -> bool,
    chainable: &'s dyn Fn(&str) -> bool,
}

impl AccScan<'_, '_> {
    // @sace-calls chain_step
    // @sace-calls eval
    // @sace-calls join
    // @sace-calls refine_on_edge
    // @sace-calls forget_bindings
    // @sace-calls walk
    /// Records in `ev` how every candidate write of `stmts` (run from `sim`) moves its local.
    fn run(&self, stmts: &[MirStmt], sim: &mut RangeEnv, chains: &mut BTreeMap<String, Chain>, ev: &mut AccEvidence) {
        let cx = self.cx;
        for stmt in stmts {
            match stmt {
                MirStmt::Let { name, value, .. } => match self.chain_step(value, sim, chains) {
                    Some(c) if (self.chainable)(name) => {
                        chains.insert(name.clone(), c);
                    }
                    _ => {
                        chains.remove(name);
                    }
                },
                MirStmt::Assign { place, value } if (self.candidate)(&place.local) => {
                    let slot = ev.entry(place.local.clone()).or_insert(None);
                    *slot = match (self.chain_step(value, sim, chains), slot.take()) {
                        (Some((acc, d, u)), Some((hull, down, up))) if acc == place.local => {
                            down.checked_add(d).zip(up.checked_add(u)).map(|(d, u)| (hull, d, u))
                        }
                        (None, Some((hull, down, up))) => cx.eval(value, sim).map(|r| (hull.join(r), down, up)),
                        _ => None,
                    };
                }
                MirStmt::If { cond, then_body, else_body } => {
                    let (mut t, mut e) = (sim.clone(), sim.clone());
                    cx.refine_on_edge(cond, true, &mut t);
                    cx.refine_on_edge(cond, false, &mut e);
                    self.run(then_body, &mut t, &mut chains.clone(), ev);
                    self.run(else_body, &mut e, &mut chains.clone(), ev);
                }
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        let mut a = sim.clone();
                        super::range::forget_bindings(&mut a, arm);
                        self.run(&arm.body, &mut a, &mut chains.clone(), ev);
                    }
                }
                _ => {}
            }
            if !cx.walk(std::slice::from_ref(stmt), sim, &mut None) {
                return;
            }
        }
    }

    // @sace-calls eval
    /// The [`Chain`] of `e`: a candidate's current value, a chained temporary, or one of those
    /// plus or minus a bounded term.
    fn chain_step(&self, e: &MirExpr, env: &RangeEnv, chains: &BTreeMap<String, Chain>) -> Option<Chain> {
        let (base, delta, minus) = match &e.kind {
            MirExprKind::Local(n) if (self.candidate)(n) => return Some((n.clone(), WideInt::ZERO, WideInt::ZERO)),
            MirExprKind::Local(n) => return chains.get(n).cloned(),
            MirExprKind::Binary { op: BinOp::Add, lhs, rhs } => match self.chain_step(lhs, env, chains) {
                Some(c) => (c, rhs, false),
                None => (self.chain_step(rhs, env, chains)?, lhs, false),
            },
            MirExprKind::Binary { op: BinOp::Sub, lhs, rhs } => (self.chain_step(lhs, env, chains)?, rhs, true),
            _ => return None,
        };
        let r = self.cx.eval(delta, env)?;
        // The change is `+r` (or `-r`): its most negative and most positive values.
        let (lo, hi) = if minus { (r.hi.checked_neg()?, r.lo.checked_neg()?) } else { (r.lo, r.hi) };
        Some((base.0, base.1.checked_add(lo.checked_neg()?.max(WideInt::ZERO))?, base.2.checked_add(hi.max(WideInt::ZERO))?))
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Init {
    /// Every path wrote the local (or left the block) before reading it.
    Done,
    /// Some path may continue with the local still unwritten; nothing read it yet.
    Clean,
    /// Some path may read the local before writing it.
    Read,
}

const fn init_join(a: Init, b: Init) -> Init {
    match (a, b) {
        (Init::Read, _) | (_, Init::Read) => Init::Read,
        (Init::Done, Init::Done) => Init::Done,
        _ => Init::Clean,
    }
}

// @sace-calls range_visit_expr
/// `true` if `e` reads local `name`, or lends or writes a place rooted at it.
fn reads_local(e: &MirExpr, name: &str) -> bool {
    let mut hit = false;
    range_visit_expr(e, &mut |t| match t {
        Touch::Read(x) => hit |= matches!(&x.kind, MirExprKind::Local(n) if n == name),
        Touch::Escape(p) | Touch::Write(p) => hit |= p.local == name,
    });
    hit
}

// @sace-calls init_block
/// `true` when the `Zero` store of `let name = Zero` is dead: every path through `rest` (the
/// statements after it in its block) writes the whole local or leaves before reading it.
pub(super) fn zero_store_is_dead(mir: &MirModule, name: &str, rest: &[MirStmt]) -> bool {
    init_block(mir, name, rest) == Init::Done
}

// @sace-calls init_stmt
fn init_block(mir: &MirModule, name: &str, stmts: &[MirStmt]) -> Init {
    for stmt in stmts {
        match init_stmt(mir, name, stmt) {
            Init::Clean => {}
            done_or_read => return done_or_read,
        }
    }
    Init::Clean
}

// @sace-calls reads_local
// @sace-calls init_join
// @sace-calls init_block
// @sace-calls covers_all
fn init_stmt(mir: &MirModule, name: &str, stmt: &MirStmt) -> Init {
    let read_if = |hit: bool, then: Init| if hit { Init::Read } else { then };
    match stmt {
        MirStmt::Let { value: e, .. } | MirStmt::Expr(e) | MirStmt::TrapIf { cond: e, .. } => read_if(reads_local(e, name), Init::Clean),
        MirStmt::Return(Some(e)) => read_if(reads_local(e, name), Init::Done),
        MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => Init::Done,
        MirStmt::Assign { place, value } => {
            let whole = place.local == name && place.fields.is_empty();
            read_if(reads_local(value, name) || (place.local == name && !whole), if whole { Init::Done } else { Init::Clean })
        }
        MirStmt::ArraySet { place, index, value } => {
            read_if(place.local == name || reads_local(index, name) || reads_local(value, name), Init::Clean)
        }
        MirStmt::Drop(place) => read_if(place.local == name, Init::Clean),
        MirStmt::If { cond, then_body, else_body } => {
            read_if(reads_local(cond, name), init_join(init_block(mir, name, then_body), init_block(mir, name, else_body)))
        }
        MirStmt::While { cond: head, body } | MirStmt::ForRange { start: head, body, .. } => {
            let bounds = reads_local(head, name) || matches!(stmt, MirStmt::ForRange { end, .. } if reads_local(end, name));
            read_if(bounds || init_block(mir, name, body) == Init::Read, Init::Clean)
        }
        MirStmt::Match { scrutinee, arms } => {
            let start = if covers_all(mir, &scrutinee.ty, arms) { Init::Done } else { Init::Clean };
            let arms_init = arms.iter().fold(start, |acc, arm| init_join(acc, init_block(mir, name, &arm.body)));
            read_if(reads_local(scrutinee, name), arms_init)
        }
    }
}

/// `true` if some arm of a `match` on `ty` runs for every scrutinee value.
fn covers_all(mir: &MirModule, ty: &MirType, arms: &[MirArm]) -> bool {
    let has = |tag: i128| {
        arms.iter().any(|a| match &a.pattern {
            MirPattern::Variant { tag: t, .. } => i128::from(*t) == tag,
            MirPattern::Bool(b) => i128::from(*b) == tag,
            _ => false,
        })
    };
    arms.iter().any(|a| a.pattern == MirPattern::Wildcard)
        || match ty {
            MirType::Bool => has(0) && has(1),
            MirType::Choice(c) => mir
                .choices
                .get(c)
                .is_some_and(|c| !c.variants.is_empty() && c.variants.iter().all(|v| has(i128::from(v.tag)))),
            _ => false,
        }
}

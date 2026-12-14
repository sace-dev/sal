//! Sound integer interval analysis for LLVM IR check elision.
//!
//! An [`IntRange`] `[lo, hi]` over-approximates, in exact `WideInt` arithmetic, every value an
//! integer expression can hold on a path that has not trapped. A local missing from a
//! [`RangeEnv`] is unconstrained (its full type range), so a join keeps only the locals both
//! sides know. Every checked SAL operation either produces an in-range value or traps, so a
//! result range may be clamped to its type. The rules that keep the facts sound:
//!
//! * locals whose address escapes (`edit` call arguments, `arraySet`, `Drop`) are never tracked;
//! * an integer field of a record local is keyed by its path (`plan.last`, `pushed.ring.next`,
//!   see [`super::range_field`]); writing the local, the field or a prefix of it, or binding
//!   it in a `match` arm, forgets every path below;
//! * a loop head keeps only the facts of body-written locals that one iteration provably
//!   preserves ([`RangeCx::loop_head_env`]), and forgets the rest;
//! * function return ranges start from "unknown" for every callee and are refined by a few
//!   descending passes, each sound on its own (recursion included); a small callee is also
//!   re-walked under its call site's argument facts ([`RangeCx::call_facts`]);
//! * falling off the end of a function, or a bare `return`, contributes the zero return value.

use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirArm, MirExpr, MirExprKind, MirModule, MirPattern, MirPlace, MirStmt, MirType};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

pub(super) use super::range_field::{forget_root, key_root};
pub(super) use super::range_visit::{Touch, assigned_locals, range_visit_expr, range_visit_stmts};
use sal_core::numeric::wide::WideInt;

/// Known integer ranges of locals and of record-local field paths; an absent key may hold any
/// value of its type.
pub(super) type RangeEnv = BTreeMap<String, IntRange>;

/// What the `return`s of a body produce: `""` for an integer value, the field path for each
/// known integer field of a record value (`None`: no return seen yet).
pub(super) type RetFacts = Option<RangeEnv>;

/// Closed mathematical integer interval `[lo, hi]` with `lo <= hi`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct IntRange {
    pub lo: WideInt,
    pub hi: WideInt,
}

impl IntRange {
    pub(super) fn exact(v: impl Into<WideInt>) -> Self {
        let v = v.into();
        Self { lo: v, hi: v }
    }

    pub(super) fn full(w: IntWidth) -> Self {
        let signed = w.is_signed();
        let limit = WideInt::ONE << (w.bit_width() - u32::from(signed));
        Self { lo: if signed { -limit } else { WideInt::ZERO }, hi: limit - 1 }
    }

    pub(super) fn join(self, other: Self) -> Self {
        Self { lo: self.lo.min(other.lo), hi: self.hi.max(other.hi) }
    }

    /// `self` restricted to the values of `w` (`full(w)` when disjoint: such a path always traps).
    pub(super) fn clamp(self, w: IntWidth) -> Self {
        let bounds = Self::full(w);
        let (lo, hi) = (self.lo.max(bounds.lo), self.hi.min(bounds.hi));
        if lo <= hi { Self { lo, hi } } else { bounds }
    }

    pub(super) fn fits(self, w: IntWidth) -> bool {
        let bounds = Self::full(w);
        self.lo >= bounds.lo && self.hi <= bounds.hi
    }

    pub(super) fn contains(self, v: impl Into<WideInt>) -> bool {
        let v = v.into();
        self.lo <= v && v <= self.hi
    }

    fn mul(self, rhs: Self) -> Option<Self> {
        let corners = [
            self.lo.checked_mul(rhs.lo)?,
            self.lo.checked_mul(rhs.hi)?,
            self.hi.checked_mul(rhs.lo)?,
            self.hi.checked_mul(rhs.hi)?,
        ];
        let lo = corners.iter().copied().min()?;
        let hi = corners.iter().copied().max()?;
        Some(Self { lo, hi })
    }
}

/// `[0, 2^k - 1]` for the smallest `k` covering non-negative `v`: every `|` / `^` of values
/// in `[0, v]` stays below the next power of two.
fn ll_ones_cover(v: WideInt) -> WideInt {
    // The caller supplies a non-negative SAL value (at most 128 bits).
    (WideInt::ONE << (256 - v.leading_zeros())) - 1
}

/// Truncating remainder (sign of the dividend, `|result| <= min(|l|, |divisor| - 1)`) by a
/// divisor of magnitude at most `m + 1`; a dividend smaller in magnitude is itself.
fn ll_rem_range(l: IntRange, m: WideInt, min_divisor: WideInt) -> IntRange {
    if l.lo > -min_divisor && l.hi < min_divisor {
        return l;
    }
    let lo = if l.lo >= 0 { WideInt::ZERO } else { l.lo.max(-m) };
    let hi = if l.hi <= 0 { WideInt::ZERO } else { l.hi.min(m) };
    IntRange { lo, hi }
}

// @sace-calls mul
// @sace-calls ll_ones_cover
// @sace-calls ll_rem_range
/// Exact range of `op` on operands in `l` / `r`, *before* any overflow check (`None`: unknown).
/// `Div` is only modelled where truncating, flooring, and Euclidean semantics agree
/// (non-negative dividend, positive divisor); `%` truncates like every backend (the result
/// takes the dividend's sign), and `>>` is arithmetic on the exact value (logical for the
/// always non-negative unsigned types), monotone in the value and toward `0` / `-1` in the
/// count. Bitwise `&` / `|` / `^` never overflow.
pub(super) fn binop_range(op: BinOp, l: IntRange, r: IntRange) -> Option<IntRange> {
    match op {
        BinOp::Add => Some(IntRange { lo: l.lo.checked_add(r.lo)?, hi: l.hi.checked_add(r.hi)? }),
        BinOp::Sub => Some(IntRange { lo: l.lo.checked_sub(r.hi)?, hi: l.hi.checked_sub(r.lo)? }),
        BinOp::Mul => l.mul(r),
        BinOp::Div if l.lo >= 0 && r.lo >= 1 => Some(IntRange { lo: l.lo / r.hi, hi: l.hi / r.lo }),
        BinOp::Rem if r.lo >= 1 => Some(ll_rem_range(l, r.hi - 1, r.lo)),
        BinOp::Rem if r.hi <= -1 => Some(ll_rem_range(l, r.lo.checked_neg()? - 1, r.hi.checked_neg()?)),
        BinOp::BitAnd if l.lo == l.hi && r.lo == r.hi => Some(IntRange::exact(l.lo & r.lo)),
        BinOp::BitAnd => match (l.lo >= 0, r.lo >= 0) {
            (true, true) => Some(IntRange { lo: WideInt::ZERO, hi: l.hi.min(r.hi) }),
            (true, false) => Some(IntRange { lo: WideInt::ZERO, hi: l.hi }),
            (false, true) => Some(IntRange { lo: WideInt::ZERO, hi: r.hi }),
            (false, false) => None,
        },
        BinOp::BitOr if l.lo >= 0 && r.lo >= 0 => Some(IntRange { lo: l.lo.max(r.lo), hi: ll_ones_cover(l.hi.max(r.hi)) }),
        BinOp::BitXor if l.lo >= 0 && r.lo >= 0 => Some(IntRange { lo: WideInt::ZERO, hi: ll_ones_cover(l.hi.max(r.hi)) }),
        BinOp::Shr if r.lo >= 0 => {
            let (few, many) = (r.lo.min(WideInt::from(127)).as_u32(), r.hi.min(WideInt::from(127)).as_u32());
            let lo = if l.lo >= 0 { l.lo >> many } else { l.lo >> few };
            let hi = if l.hi >= 0 { l.hi >> few } else { l.hi >> many };
            Some(IntRange { lo, hi })
        }
        _ => None,
    }
}

// @sace-calls key_root
/// Forget (widen to unknown) every local in `names`, with all of its field paths.
pub(super) fn forget_locals(env: &mut RangeEnv, names: &BTreeSet<String>) {
    env.retain(|k, _| !names.contains(key_root(k)));
}

// @sace-calls join
/// Control-flow join: the keys known on both sides, with the union of their ranges.
pub(super) fn join_env(a: &RangeEnv, b: &RangeEnv) -> RangeEnv {
    a.iter().filter_map(|(k, ra)| b.get(k).map(|rb| (k.clone(), ra.join(*rb)))).collect()
}

/// Per-function analysis context: callee return facts, the untracked (escaping) locals, and
/// (with [`RangeCx::with_module`]) the callees re-walked under their call sites' facts.
pub(super) struct RangeCx<'a> {
    pub(super) fns: &'a RangeEnv,
    /// Exact live MIR expression addresses with a separately certified UInt8 bound.
    pub(super) byte_casts: BTreeSet<usize>,
    pub(super) escaped: BTreeSet<String>,
    pub(super) mir: Option<&'a MirModule>,
    /// Context-sensitive callee walks above this one.
    pub(super) depth: u32,
    /// [`RangeCx::call_facts`] by callee and argument facts.
    pub(super) memo: RefCell<BTreeMap<String, RetFacts>>,
}

impl<'a> RangeCx<'a> {
    // @sace-calls range_visit_stmts
    pub(super) fn new(fns: &'a RangeEnv, body: &[MirStmt]) -> Self {
        let mut escaped = BTreeSet::new();
        range_visit_stmts(body, &mut |t| {
            if let Touch::Escape(p) = t {
                escaped.insert(p.local.clone());
            }
        });
        Self { fns, escaped, byte_casts: BTreeSet::new(), mir: None, depth: 0, memo: RefCell::default() }
    }

    /// Also re-walk small callees of `mir` under each call site's argument facts.
    pub(super) fn with_module(self, mir: &'a MirModule) -> Self {
        Self { mir: Some(mir), ..self }
    }

    // @sace-calls new
    /// The context of a callee body walked one call deeper.
    pub(super) fn nested(&self, body: &[MirStmt]) -> RangeCx<'a> {
        RangeCx { mir: self.mir, depth: self.depth + 1, ..RangeCx::new(self.fns, body) }
    }

    pub(super) fn is_escaped(&self, name: &str) -> bool {
        self.escaped.contains(name)
    }

    // @sace-calls exact
    // @sace-calls full
    // @sace-calls clamp
    // @sace-calls binop_range
    // @sace-calls ret_or_field
    /// Range of an integer-typed `e` under `env` (`None` for non-integer expressions).
    pub(super) fn eval(&self, e: &MirExpr, env: &RangeEnv) -> Option<IntRange> {
        let w = e.ty.int_width()?;
        let raw = match &e.kind {
            MirExprKind::Int(n) => Some(IntRange::exact(*n)),
            MirExprKind::Zero => Some(IntRange::exact(0)),
            MirExprKind::Local(name) => env.get(name).copied(),
            MirExprKind::Unary { op: sal_core::ast::UnaryOp::Neg, operand } => {
                let r = self.eval(operand, env)?;
                Some(IntRange { lo: r.hi.checked_neg()?, hi: r.lo.checked_neg()? })
            }
            MirExprKind::Cast(inner) => {
                let mut range = self.eval(inner, env)?;
                if self.byte_casts.contains(&std::ptr::from_ref(e).addr()) {
                    range = range.clamp(IntWidth::UInt8);
                }
                // A non-trapping integer conversion preserves mathematical values,
                // including signed induction bounds widened to UInt128. Never use
                // a partial intersection to justify eliminating an overflow check.
                return Some(if range.fits(w) { range } else { IntRange::full(w) });
            }
            MirExprKind::BitCount(_, x) => x.ty.int_width().map(|xw| IntRange { lo: WideInt::ZERO, hi: WideInt::from(xw.bit_width()) }),
        MirExprKind::Wrapping { .. } => Some(IntRange::full(w)),
            MirExprKind::Call { .. } | MirExprKind::Field { .. } => self.ret_or_field(e, env),
            MirExprKind::Binary { op, lhs, rhs } => {
                self.eval(lhs, env).zip(self.eval(rhs, env)).and_then(|(l, r)| binop_range(*op, l, r))
            }
            // @sace-calls slice_len
            MirExprKind::View { op: sal_mir::mir::ViewOp::SliceLength, args } => args.first().and_then(|s| self.slice_len(s, env)),
            _ => None,
        };
        Some(raw.map_or(IntRange::full(w), |r| r.clamp(w)))
    }

    // @sace-calls key_root
    // @sace-calls value_facts
    // @sace-calls forget_root
    /// Strong update of `path` (a local, or a field path of one) of type `ty` to the facts of
    /// `value` (`None`: unknown); every field path below `path` is forgotten first.
    fn bind_path(&self, env: &mut RangeEnv, path: &str, ty: &MirType, value: Option<&MirExpr>) {
        let tracked = !self.escaped.contains(key_root(path));
        let facts = value.filter(|_| tracked).map(|v| self.value_facts(ty, v, env)).unwrap_or_default();
        forget_root(env, path);
        for (k, r) in facts {
            env.insert(if k.is_empty() { path.to_string() } else { format!("{path}.{k}") }, r);
        }
    }

    // @sace-calls bind_path
    /// Strong update of local `name` of type `ty` to `value` (`None`: unknown).
    pub(super) fn bind(&self, env: &mut RangeEnv, name: &str, ty: &MirType, value: Option<&MirExpr>) {
        self.bind_path(env, name, ty, value);
    }

    // @sace-calls bind_path
    /// Effect of `place = value` (a whole local or one field path of it).
    pub(super) fn assign(&self, env: &mut RangeEnv, place: &MirPlace, value: &MirExpr) {
        let path = std::iter::once(place.local.as_str()).chain(place.fields.iter().map(String::as_str)).collect::<Vec<_>>().join(".");
        self.bind_path(env, &path, &place.ty, Some(value));
    }

    // @sace-calls walk_stmt
    /// Abstractly executes `stmts`, joining return facts into `ret`; `false` if no path falls through.
    pub(super) fn walk(&self, stmts: &[MirStmt], env: &mut RangeEnv, ret: &mut RetFacts) -> bool {
        stmts.iter().enumerate().all(|(i, s)| self.walk_stmt(s, i.checked_sub(1).and_then(|j| stmts.get(j)), env, ret))
    }

    // @sace-calls bind
    // @sace-calls assign
    // @sace-calls join_env
    // @sace-calls walk_match
    // @sace-calls walk_loop
    // @sace-calls refine_on_edge
    // @sace-calls value_facts
    // @sace-calls exact
    fn walk_stmt(&self, stmt: &MirStmt, prev: Option<&MirStmt>, env: &mut RangeEnv, ret: &mut RetFacts) -> bool {
        match stmt {
            MirStmt::Let { name, ty, value } => self.bind(env, name, ty, Some(value)),
            MirStmt::Assign { place, value } => self.assign(env, place, value),
            MirStmt::If { cond, then_body, else_body } => {
                if let MirExprKind::Binary { op, lhs, rhs } = &cond.kind
                    && matches!(op, BinOp::Le | BinOp::Ge)
                    && matches!((&lhs.kind, &rhs.kind), (MirExprKind::Local(_), MirExprKind::Local(_)))
                    && let (Some(a), Some(b)) = (self.eval(lhs, env), self.eval(rhs, env))
                    && (a.hi < b.lo || b.hi < a.lo)
                {
                    let truth = (a.hi < b.lo) == (*op == BinOp::Le);
                    return self.walk(if truth { then_body } else { else_body }, env, ret);
                }
                // @sace-calls inline_bool_cond
                let (c, flip) = super::range_refine::inline_bool_cond(prev, cond);
                let mut t = env.clone();
                self.refine_on_edge(c, !flip, &mut t);
                self.refine_on_edge(c, flip, env);
                let falls_t = self.walk(then_body, &mut t, ret);
                let falls_e = self.walk(else_body, env, ret);
                match (falls_t, falls_e) {
                    (true, true) => *env = join_env(&t, env),
                    (true, false) => *env = t,
                    (false, true) => {}
                    (false, false) => return false,
                }
            }
            MirStmt::Match { arms, .. } => return self.walk_match(arms, env, ret),
            MirStmt::While { .. } | MirStmt::ForRange { .. } => self.walk_loop(stmt, env, ret),
            MirStmt::TrapIf { cond, .. } => self.refine_on_edge(cond, false, env),
            MirStmt::Break | MirStmt::Continue => return false,
            MirStmt::Return(value) => {
                let facts = match value {
                    Some(v) => self.value_facts(&v.ty, v, env),
                    None => RangeEnv::from([(String::new(), IntRange::exact(0))]),
                };
                *ret = Some(ret.take().map_or_else(|| facts.clone(), |cur| join_env(&cur, &facts)));
                return false;
            }
            _ => {}
        }
        true
    }

    // @sace-calls assigned_locals
    // @sace-calls forget_root
    // @sace-calls eval
    // @sace-calls refine_on_edge
    // @sace-calls loop_head_env
    // @sace-calls loop_exit_env
    // @sace-calls walk
    /// A `while` / `for` loop: the body runs from the inductive head facts, and the loop exits
    /// with [`RangeCx::loop_exit_env`].
    fn walk_loop(&self, stmt: &MirStmt, env: &mut RangeEnv, ret: &mut RetFacts) {
        let (body, cond, var) = match stmt {
            MirStmt::While { cond, body } => (body, Some(cond), None),
            MirStmt::ForRange { var, start, end, body, .. } => {
                let span = self.eval(start, env).zip(self.eval(end, env)).map(|(s, e)| IntRange { lo: s.lo, hi: e.hi - 1 });
                let fixed = !assigned_locals(body).contains(var) && !self.is_escaped(var);
                forget_root(env, var);
                (body, None, Some((var, span.filter(|r| fixed && r.lo <= r.hi))))
            }
            _ => return,
        };
        let enter = |e: &mut RangeEnv| {
            if let Some(c) = cond {
                self.refine_on_edge(c, true, e);
            }
            if let Some((v, span)) = var {
                forget_root(e, v);
                e.extend(span.map(|r| (v.clone(), r)));
            }
        };
        let head = self.loop_head_env(body, env, &enter);
        let mut inner = head.clone();
        enter(&mut inner);
        let body_entry = inner.clone();
        self.walk(body, &mut inner, ret);
        *env = self.loop_exit_env(body, cond, head, &body_entry);
    }

    // @sace-calls forget_bindings
    // @sace-calls join_env
    // @sace-calls walk
    fn walk_match(&self, arms: &[MirArm], env: &mut RangeEnv, ret: &mut RetFacts) -> bool {
        let covered = arms.iter().any(|a| a.pattern == MirPattern::Wildcard);
        let mut out = (!covered).then(|| env.clone());
        for arm in arms {
            let mut a = env.clone();
            forget_bindings(&mut a, arm);
            if self.walk(&arm.body, &mut a, ret) {
                out = Some(out.map_or_else(|| a.clone(), |o| join_env(&o, &a)));
            }
        }
        let Some(o) = out else { return false };
        *env = o;
        true
    }
}

// @sace-calls forget_root
/// Forget the payload locals bound by `arm` (they are fresh copies of unknown fields).
pub(super) fn forget_bindings(env: &mut RangeEnv, arm: &MirArm) {
    if let MirPattern::Variant { bindings, .. } = &arm.pattern {
        for b in bindings {
            forget_root(env, &b.local);
        }
    }
}

// @sace-calls new
// @sace-calls with_module
// @sace-calls exact
// @sace-calls full
// @sace-calls clamp
// @sace-calls walk
// @sace-calls join_env
fn summarize_return(mir: &MirModule, f: &sal_mir::mir::MirFunction, fns: &RangeEnv, next: &mut RangeEnv) {
    let cx = RangeCx::new(fns, &f.body).with_module(mir);
    let mut ret = None;
    if cx.walk(&f.body, &mut RangeEnv::new(), &mut ret) {
        ret = Some(match f.ret {
            MirType::Int(_) => join_env(&ret.unwrap_or_default(), &RangeEnv::from([(String::new(), IntRange::exact(0))])),
            _ => RangeEnv::new(),
        });
    }
    match (&f.ret, ret) {
        (MirType::Int(w), r) => {
            let r = r.and_then(|r| r.get("").copied()).map_or(IntRange::full(*w), |r| r.clamp(*w));
            next.insert(f.name.clone(), r);
        }
        (MirType::Record(_), Some(r)) => next.extend(r.into_iter().map(|(k, v)| (format!("{}.{k}", f.name), v))),
        _ => {}
    }
}

// @sace-calls summarize_return
// @sace-calls range_visit_stmts
/// Seed the analysis with call-independent leaf results. Only callers need
/// further passes, including recursive components whose facts start unknown.
pub(super) fn module_fn_ranges(mir: &MirModule) -> RangeEnv {
    let mut leaves = RangeEnv::new();
    let mut callers = Vec::new();
    let empty = RangeEnv::new();
    for f in &mir.functions {
        if !matches!(f.ret, MirType::Int(_) | MirType::Record(_)) { continue; }
        let mut calls = false;
        range_visit_stmts(&f.body, &mut |t| {
            if let Touch::Read(e) = t {
                calls |= matches!(e.kind, MirExprKind::Call { .. });
            }
        });
        if calls {
            callers.push(f);
        } else {
            summarize_return(mir, f, &empty, &mut leaves);
        }
    }
    if callers.is_empty() { return leaves; }
    let mut fns = leaves.clone();
    for _ in 0..3 {
        let mut next = leaves.clone();
        for f in &callers {
            summarize_return(mir, f, &fns, &mut next);
        }
        if next == fns { break; }
        fns = next;
    }
    fns
}

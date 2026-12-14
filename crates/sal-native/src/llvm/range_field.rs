//! Record-field, interprocedural, and loop-head facts for [`super::range`].
//!
//! * **Field paths.** An integer field of a record local is keyed `local.field[.field..]`
//!   (MIR local names never contain `.`). A path is only ever read through the same local,
//!   and SAL has no aliasing besides `edit` / `arraySet` / `Drop` places, whose locals are
//!   never tracked; so every write to the local, the field, or a prefix of it (which
//!   [`forget_root`] widens) is the only way a path's value changes.
//! * **Calls.** A small callee is re-walked with the facts of its call site's value
//!   arguments bound to its parameters ([`RangeCx::call_facts`], at most
//!   [`MAX_CALL_DEPTH`] deep and memoized). Facts of the callee's arguments only narrow the
//!   states the walk starts from, so the returned facts cover every return of that call.
//!   Deeper calls, large callees, and externs fall back to the context-free module summary.
//! * **Loop heads.** [`RangeCx::loop_head_env`] keeps a fact at the head only when it
//!   contains the entry value and every value one iteration can end with (checked by walking
//!   the body from the candidate head): an inductive invariant. A body that can `continue`
//!   (which skips the end of the body) keeps only the facts of locals it never binds.

use super::range::{IntRange, RangeCx, RangeEnv, RetFacts, assigned_locals, binop_range, forget_bindings, forget_locals, join_env};
use sal_core::ast::BinOp;
use sal_core::numeric::IntWidth;
use sal_core::numeric::wide::WideInt;
use sal_mir::mir::{MirArg, MirExpr, MirExprKind, MirPattern, MirStmt, MirType, ViewOp};
use std::collections::BTreeSet;

/// Deepest chain of context-sensitive callee walks below one function.
const MAX_CALL_DEPTH: u32 = 3;

/// Synthetic field key storing a tracked `Slice<T>` local's length range (never a SAL field).
const SLICE_LEN_FIELD: &str = "$len";

/// Largest callee body (statements, recursively) re-walked under its call site's facts.
const MAX_CALLEE_STMTS: usize = 40;

/// Most candidate refinements of a loop head before falling back to forgetting its writes.
const MAX_LOOP_ROUNDS: usize = 8;

/// The local a fact key belongs to (`plan` for `plan.last`).
pub(super) fn key_root(key: &str) -> &str {
    key.split_once('.').map_or(key, |(root, _)| root)
}

/// Forget `path` (a local or a field path) and every field path below it.
pub(super) fn forget_root(env: &mut RangeEnv, path: &str) {
    env.retain(|k, _| k.strip_prefix(path).is_none_or(|rest| !rest.is_empty() && !rest.starts_with('.')));
}

/// `path.key`, or `path` itself for the value key `""`.
fn field_key(path: &str, key: &str) -> String {
    if key.is_empty() { path.to_string() } else { format!("{path}.{key}") }
}

/// `local[.field..]` when `e` reads a local or a field path of one.
fn local_path(e: &MirExpr) -> Option<String> {
    match &e.kind {
        MirExprKind::Local(n) => Some(n.clone()),
        MirExprKind::Field { base, field } => Some(format!("{}.{field}", local_path(base)?)),
        _ => None,
    }
}

/// The facts of every field path strictly below `path`, keyed relative to it.
fn facts_below(env: &RangeEnv, path: &str) -> RangeEnv {
    let prefix = format!("{path}.");
    env.iter().filter_map(|(k, r)| k.strip_prefix(&prefix).map(|rest| (rest.to_string(), *r))).collect()
}

/// Statements in `stmts`, nested bodies included.
fn range_stmt_count(stmts: &[MirStmt]) -> usize {
    stmts
        .iter()
        .map(|s| {
            1 + match s {
                MirStmt::If { then_body, else_body, .. } => range_stmt_count(then_body) + range_stmt_count(else_body),
                MirStmt::Match { arms, .. } => arms.iter().map(|a| range_stmt_count(&a.body)).sum(),
                MirStmt::ForRange { body, .. } | MirStmt::While { body, .. } => range_stmt_count(body),
                _ => 0,
            }
        })
        .sum()
}

/// `true` if `stmts` can leave the enclosing loop early: `break` (`want_break`) or `continue`,
/// outside nested loops.
fn loop_jumps(stmts: &[MirStmt], want_break: bool) -> bool {
    stmts.iter().any(|s| match s {
        MirStmt::Break => want_break,
        MirStmt::Continue => !want_break,
        MirStmt::If { then_body, else_body, .. } => loop_jumps(then_body, want_break) || loop_jumps(else_body, want_break),
        MirStmt::Match { arms, .. } => arms.iter().any(|a| loop_jumps(&a.body, want_break)),
        _ => false,
    })
}

// @sace-calls assigned_locals
/// Every local `stmts` writes or (re)declares: assignment targets, `let`s, `for` variables
/// and `match` bindings, at any depth.
fn bound_locals(stmts: &[MirStmt]) -> BTreeSet<String> {
    let mut out = assigned_locals(stmts);
    let mut todo: Vec<&[MirStmt]> = vec![stmts];
    while let Some(block) = todo.pop() {
        for s in block {
            match s {
                MirStmt::Let { name, .. } => {
                    out.insert(name.clone());
                }
                MirStmt::If { then_body, else_body, .. } => todo.extend([then_body.as_slice(), else_body.as_slice()]),
                MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => todo.push(body),
                MirStmt::Match { arms, .. } => {
                    for a in arms {
                        if let MirPattern::Variant { bindings, .. } = &a.pattern {
                            out.extend(bindings.iter().map(|b| b.local.clone()));
                        }
                        todo.push(&a.body);
                    }
                }
                _ => {}
            }
        }
    }
    out
}

impl RangeCx<'_> {
    // @sace-calls eval
    // @sace-calls clamp
    // @sace-calls record_facts
    // @sace-calls slice_len
    /// Facts of the value of `e` (of type `ty`), keyed relative to it: `""` for an integer,
    /// field paths for the known integer fields of a record.
    pub(super) fn value_facts(&self, ty: &MirType, e: &MirExpr, env: &RangeEnv) -> RangeEnv {
        match ty {
            MirType::Int(w) => self.eval(e, env).map(|r| RangeEnv::from([(String::new(), r.clamp(*w))])).unwrap_or_default(),
            MirType::Record(_) => self.record_facts(e, env),
            MirType::Slice(_) => self.slice_len(e, env).map(|r| RangeEnv::from([(SLICE_LEN_FIELD.to_string(), r)])).unwrap_or_default(),
            _ => RangeEnv::new(),
        }
    }


    // @sace-calls local_path
    // @sace-calls eval
    // @sace-calls binop_range
    // @sace-calls exact
    // @sace-calls full
    /// Sound non-negative length range of a `Slice<T>` expression under `env`.
    pub(super) fn slice_len(&self, e: &MirExpr, env: &RangeEnv) -> Option<IntRange> {
        let nonneg = IntRange { lo: WideInt::ZERO, hi: IntRange::full(IntWidth::Int64).hi };
        match &e.kind {
            MirExprKind::Local(n) => Some(env.get(&format!("{n}.{SLICE_LEN_FIELD}")).copied().unwrap_or(nonneg)),
            MirExprKind::Field { .. } => Some(
                local_path(e)
                    .and_then(|p| env.get(&format!("{p}.{SLICE_LEN_FIELD}")).copied())
                    .unwrap_or(nonneg),
            ),
            MirExprKind::View { op: ViewOp::AsSlice, args } => match args.first().map(|a| &a.ty) {
                Some(MirType::Array(_, len)) => Some(IntRange::exact(i128::try_from(*len).ok()?)),
                _ => Some(nonneg),
            },
            MirExprKind::View { op: ViewOp::SubSlice, args } => {
                let [src, lo, hi] = args.as_slice() else { return Some(nonneg) };
                let parent = self.slice_len(src, env).unwrap_or(nonneg);
                let (Some(a), Some(b)) = (self.eval(lo, env), self.eval(hi, env)) else {
                    return Some(IntRange { lo: WideInt::ZERO, hi: parent.hi });
                };
                let diff = binop_range(BinOp::Sub, b, a)?;
                let (lo_b, hi_b) = (diff.lo.max(WideInt::ZERO), diff.hi.min(parent.hi));
                Some(if lo_b <= hi_b { IntRange { lo: lo_b, hi: hi_b } } else { IntRange { lo: WideInt::ZERO, hi: parent.hi } })
            }
            _ => Some(nonneg),
        }
    }

    // @sace-calls local_path
    // @sace-calls facts_below
    // @sace-calls value_facts
    // @sace-calls field_key
    // @sace-calls call_facts
    /// Field facts of the record value of `e` (keyed by field path).
    pub(super) fn record_facts(&self, e: &MirExpr, env: &RangeEnv) -> RangeEnv {
        match &e.kind {
            MirExprKind::Local(_) | MirExprKind::Field { .. } => local_path(e).map(|p| facts_below(env, &p)).unwrap_or_default(),
            MirExprKind::Record { fields, .. } => fields
                .iter()
                .flat_map(|(f, x)| self.value_facts(&x.ty, x, env).into_iter().map(move |(k, r)| (field_key(f, &k), r)))
                .collect(),
            MirExprKind::Call { callee, args } => {
                self.call_facts(callee, args, env).unwrap_or_else(|| facts_below(self.fns, callee))
            }
            _ => RangeEnv::new(),
        }
    }

    // @sace-calls call_facts
    // @sace-calls record_facts
    /// Range of an integer call or field read (`None`: unknown). A call's context facts and
    /// its module summary both hold, so their intersection does.
    pub(super) fn ret_or_field(&self, e: &MirExpr, env: &RangeEnv) -> Option<IntRange> {
        match &e.kind {
            MirExprKind::Call { callee, args } => {
                let summary = self.fns.get(callee).copied();
                match (self.call_facts(callee, args, env).and_then(|f| f.get("").copied()), summary) {
                    (Some(c), Some(s)) if c.lo.max(s.lo) <= c.hi.min(s.hi) => Some(IntRange { lo: c.lo.max(s.lo), hi: c.hi.min(s.hi) }),
                    (Some(c), _) => Some(c),
                    (None, s) => s,
                }
            }
            MirExprKind::Field { base, field } => self.record_facts(base, env).get(field).copied(),
            _ => None,
        }
    }

    // @sace-calls range_stmt_count
    // @sace-calls nested
    // @sace-calls value_facts
    // @sace-calls field_key
    // @sace-calls walk
    // @sace-calls is_escaped
    // @sace-calls exact
    /// Facts of what a call of `callee` with `args` returns, from re-walking a small callee
    /// with its parameters bound to the arguments' facts (`None`: not analysed here).
    pub(super) fn call_facts(&self, callee: &str, args: &[MirArg], env: &RangeEnv) -> RetFacts {
        let mir = self.mir?;
        if self.depth >= MAX_CALL_DEPTH {
            return None;
        }
        let f = mir.functions.iter().find(|f| f.name == callee)?;
        if f.params.len() != args.len() || range_stmt_count(&f.body) > MAX_CALLEE_STMTS {
            return None;
        }
        let cx = self.nested(&f.body);
        let mut start = RangeEnv::new();
        for (p, a) in f.params.iter().zip(args) {
            if let MirArg::Value(x) = a
                && !cx.is_escaped(&p.name)
            {
                start.extend(self.value_facts(&p.ty, x, env).into_iter().map(|(k, r)| (field_key(&p.name, &k), r)));
            }
        }
        let key = format!("{callee}{start:?}");
        if let Some(hit) = self.memo.borrow().get(&key) {
            return hit.clone();
        }
        let mut ret = None;
        if cx.walk(&f.body, &mut start, &mut ret) {
            // Falling off the end returns the zero value: `0`, or zero fields (left unknown).
            let zero = match f.ret {
                MirType::Int(_) => RangeEnv::from([(String::new(), IntRange::exact(0))]),
                _ => RangeEnv::new(),
            };
            ret = Some(ret.map_or_else(|| zero.clone(), |r: RangeEnv| join_env(&r, &zero)));
        }
        self.memo.borrow_mut().insert(key, ret.clone());
        ret
    }

    // @sace-calls bound_locals
    // @sace-calls forget_locals
    // @sace-calls loop_jumps
    // @sace-calls walk
    // @sace-calls join_env
    /// Facts at the head of every iteration of a loop over `body` entered with `entry`;
    /// `enter` turns head facts into the body's entry facts (the `while` condition holds, the
    /// `for` variable is in range). Only inductive facts survive (see the module docs).
    pub(super) fn loop_head_env(&self, body: &[MirStmt], entry: &RangeEnv, enter: &dyn Fn(&mut RangeEnv)) -> RangeEnv {
        let mut base = entry.clone();
        forget_locals(&mut base, &bound_locals(body));
        if loop_jumps(body, false) {
            return base;
        }
        let max_hi = IntRange::full(IntWidth::UInt128).hi;
        let min_lo = IntRange::full(IntWidth::Int128).lo;
        let mut head = entry.clone();
        let mut widened = false;
        for _ in 0..MAX_LOOP_ROUNDS {
            let mut inner = head.clone();
            enter(&mut inner);
            let next = if self.walk(body, &mut inner, &mut None) { join_env(entry, &inner) } else { entry.clone() };
            if next == head {
                return head;
            }
            let contained = head.iter().all(|(k, hr)| next.get(k).is_some_and(|nr| nr.lo >= hr.lo && nr.hi <= hr.hi));
            if contained && !widened {
                // One narrowing pass from the post-fixpoint to tighten widened bounds.
                head = next;
                widened = true;
                continue;
            }
            let mut grown = RangeEnv::new();
            for (k, hr) in &head {
                let Some(nr) = next.get(k) else { continue };
                let lo = if nr.lo < hr.lo { min_lo } else { hr.lo };
                let hi = if nr.hi > hr.hi { max_hi } else { hr.hi };
                if lo > min_lo || hi < max_hi {
                    grown.insert(k.clone(), IntRange { lo, hi });
                }
            }
            if grown == head {
                return head;
            }
            head = grown;
        }
        base
    }

    // @sace-calls refine_on_edge
    // @sace-calls join_env
    // @sace-calls forget_bindings
    // @sace-calls walk
    /// Walk `stmts` collecting the abstract state at every `Break` targeting the enclosing loop.
    fn collect_breaks(&self, stmts: &[MirStmt], env: &mut RangeEnv, breaks: &mut Option<RangeEnv>) -> bool {
        for (i, stmt) in stmts.iter().enumerate() {
            match stmt {
                MirStmt::Break => {
                    *breaks = Some(breaks.take().map_or_else(|| env.clone(), |b| join_env(&b, env)));
                    return false;
                }
                MirStmt::Continue | MirStmt::Return(_) => return false,
                MirStmt::If { cond, then_body, else_body } => {
                    // @sace-calls inline_bool_cond
                    let (c, flip) = super::range_refine::inline_bool_cond(i.checked_sub(1).and_then(|j| stmts.get(j)), cond);
                    let mut t = env.clone();
                    self.refine_on_edge(c, !flip, &mut t);
                    self.refine_on_edge(c, flip, env);
                    let ft = self.collect_breaks(then_body, &mut t, breaks);
                    let fe = self.collect_breaks(else_body, env, breaks);
                    match (ft, fe) {
                        (true, true) => *env = join_env(&t, env),
                        (true, false) => *env = t,
                        (false, true) => {}
                        (false, false) => return false,
                    }
                }
                MirStmt::Match { arms, .. } => {
                    let covered = arms.iter().any(|a| a.pattern == MirPattern::Wildcard);
                    let mut out = (!covered).then(|| env.clone());
                    for arm in arms {
                        let mut a = env.clone();
                        forget_bindings(&mut a, arm);
                        if self.collect_breaks(&arm.body, &mut a, breaks) {
                            out = Some(out.map_or_else(|| a.clone(), |o| join_env(&o, &a)));
                        }
                    }
                    let Some(o) = out else { return false };
                    *env = o;
                }
                _ => {
                    if !self.walk(std::slice::from_ref(stmt), env, &mut None) {
                        return false;
                    }
                }
            }
        }
        true
    }

    // @sace-calls forget_locals
    // @sace-calls loop_jumps
    // @sace-calls refine_on_edge
    // @sace-calls collect_breaks
    // @sace-calls join_env
    // @sace-calls refine_decls
    /// Facts after a loop with invariant `head` (from [`Self::loop_head_env`]): the head facts
    /// where the `while` condition (`exit_cond`) failed, joined with every reachable `break` state.
    pub(super) fn loop_exit_env(&self, body: &[MirStmt], exit_cond: Option<&MirExpr>, head: RangeEnv, body_entry: &RangeEnv) -> RangeEnv {
        let mut out = head;
        if let Some(c) = exit_cond {
            self.refine_on_edge(c, false, &mut out);
        }
        if loop_jumps(body, true) {
            let mut cur = body_entry.clone();
            let mut breaks = None;
            self.collect_breaks(body, &mut cur, &mut breaks);
            if let Some(mut b) = breaks {
                let mut decls = BTreeSet::new();
                super::range_refine::refine_decls(body, &mut decls);
                forget_locals(&mut b, &decls);
                out = join_env(&out, &b);
            }
        }
        out
    }
}

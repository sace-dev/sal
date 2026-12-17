//! Per-function rewrites of [`super`]: known-tag `match` pruning, dead proved `return`s, and the
//! unboxing of single-variant internal functions and locals at definitions, returns and uses.
//!
//! Every edit happens in place while the node it removes is still at its original address, so
//! [`Tracker`] records exactly the sites removed code held; a statement that must become several
//! (a spliced live arm) is rebuilt only after its whole block was walked.

use super::track::{Edits, Tracker};
use super::locals::{Locals, local_facts};
use super::{ThinPlan, Unbox, known_tag, live_arm, vt_ends};
use crate::mir::refs::{LocalNames, expr_children_mut};
use crate::mir::{MirArm, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirStmt, MirType};

/// The module (functions taken out) and plan every function rewrite reads.
pub(super) struct Facts<'m> {
    pub m: &'m MirModule,
    pub plan: &'m ThinPlan,
}

/// What becomes of one statement of a block.
enum Plan {
    Keep,
    /// A `match` replaced by its live arm (none: by its scrutinee's evaluation), binding the
    /// bare value of an unboxed scrutinee.
    Splice { arm: Option<usize>, unbox: Option<Unbox> },
}

/// One function being rewritten.
struct Rw<'a, 'm> {
    facts: &'a Facts<'m>,
    name: &'a str,
    locals: Locals,
    /// Its own unboxing, when it is an unboxed function.
    own: Option<Unbox>,
    /// Its live tag, when a certified `ensures` proves it.
    proved: Option<i64>,
    names: LocalNames,
    tr: &'a mut Tracker,
    edits: Edits,
}

// @sace-calls local_facts
// @sace-calls thin_block
/// Rewrite `f` (named `name` in the plan: a clone is planned as its original).
pub(super) fn rewrite_fn(f: &mut MirFunction, name: &str, facts: &Facts<'_>, tr: &mut Tracker) -> Result<Edits, String> {
    let plan = facts.plan;
    let own = plan.unbox.get(name).cloned();
    let proved = plan.proved.contains(name).then(|| plan.only.get(name).copied()).flatten();
    let locals = local_facts(f, facts.m, &plan.only, &plan.unbox);
    let names = LocalNames::from_fn(f);
    let mut rw = Rw { facts, name, locals, own: own.clone(), proved, names, tr, edits: Edits::default() };
    rw.thin_block(&mut f.body)?;
    if let Some(u) = own {
        f.ret = u.payload;
        rw.edits.changed = true;
    }
    Ok(rw.edits)
}

/// `true` for an arm body not worth replacing by a trap (empty, or already one).
fn vt_trivial(body: &[MirStmt]) -> bool {
    matches!(body, [] | [MirStmt::TrapIf { cond: MirExpr { kind: MirExprKind::Bool(true), .. }, .. }])
}

impl Rw<'_, '_> {
    // @sace-calls delete_stmts
    // @sace-calls marker
    // @sace-calls thin_stmt
    // @sace-calls vt_ends
    // @sace-calls thin_splice
    /// Rewrite `body` in place; statements after a spliced live arm that never falls through are
    /// unreachable and dropped.
    fn thin_block(&mut self, body: &mut Vec<MirStmt>) -> Result<(), String> {
        let mut plans = Vec::with_capacity(body.len());
        let mut cut = body.len();
        for (i, stmt) in body.iter_mut().enumerate() {
            let plan = self.thin_stmt(stmt)?;
            let ends = match (&plan, &*stmt) {
                (Plan::Splice { arm: Some(k), .. }, MirStmt::Match { arms, .. }) => arms.get(*k).is_some_and(|a| vt_ends(&a.body, self.tr.marker())),
                _ => false,
            };
            plans.push(plan);
            if ends {
                cut = i + 1;
                break;
            }
        }
        if cut < body.len() {
            self.tr.delete_stmts(body.get(cut..).unwrap_or_default());
            self.edits.changed = true;
        }
        if plans.iter().all(|p| matches!(p, Plan::Keep)) {
            body.truncate(cut);
            return Ok(());
        }
        let old = std::mem::take(body);
        for (stmt, plan) in old.into_iter().zip(plans) {
            match plan {
                Plan::Keep => body.push(stmt),
                Plan::Splice { arm, unbox } => {
                    let spliced = self.thin_splice(stmt, arm, unbox.as_ref())?;
                    body.extend(spliced);
                }
            }
        }
        Ok(())
    }

    // @sace-calls thin_match
    // @sace-calls thin_return
    // @sace-calls thin_let
    // @sace-calls thin_expr
    // @sace-calls thin_block
    // @sace-calls trap
    fn thin_stmt(&mut self, stmt: &mut MirStmt) -> Result<Plan, String> {
        match stmt {
            MirStmt::Match { scrutinee, arms } => return self.thin_match(scrutinee, arms),
            MirStmt::Return(Some(e)) => {
                if self.thin_return(e)? {
                    *stmt = self.tr.trap();
                }
            }
            MirStmt::Let { name, ty, value } => self.thin_let(name, ty, value)?,
            MirStmt::Assign { value: e, .. } | MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) => self.thin_expr(e),
            MirStmt::ArraySet { index, value, .. } => {
                self.thin_expr(index);
                self.thin_expr(value);
            }
            MirStmt::If { cond, then_body, else_body } => {
                self.thin_expr(cond);
                self.thin_block(then_body)?;
                self.thin_block(else_body)?;
            }
            MirStmt::While { cond, body } => {
                self.thin_expr(cond);
                self.thin_block(body)?;
            }
            MirStmt::ForRange { start, end, body, .. } => {
                self.thin_expr(start);
                self.thin_expr(end);
                self.thin_block(body)?;
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue | MirStmt::Drop(_) => {}
        }
        Ok(Plan::Keep)
    }

    /// The unboxing of `e` when it is a call of an unboxed function or an unboxed local.
    fn thin_source(&self, e: &MirExpr) -> Option<Unbox> {
        match &e.kind {
            MirExprKind::Call { callee, .. } => self.facts.plan.unbox.get(callee).cloned(),
            MirExprKind::Local(x) => self.locals.unbox.get(x).cloned(),
            _ => None,
        }
    }

    // @sace-calls thin_source
    // @sace-calls thin_expr
    /// Rewrite `e` (an unboxed source of `u`'s choice and tag) to its bare payload in place;
    /// `false` when it is not one.
    fn thin_bare(&mut self, e: &mut MirExpr, u: &Unbox) -> bool {
        if self.thin_source(e).is_none_or(|s| s.choice != u.choice || s.tag != u.tag) {
            return false;
        }
        for c in expr_children_mut(e) {
            self.thin_expr(c);
        }
        e.ty = u.payload.clone();
        self.edits.changed = true;
        true
    }

    // @sace-calls vt_trivial
    // @sace-calls thin_source
    // @sace-calls known_tag
    // @sace-calls live_arm
    // @sace-calls thin_block
    // @sace-calls thin_expr
    // @sace-calls trap
    /// A `match` on a known tag: splice the live arm (unboxed scrutinee, or a live `_` on a call
    /// or local), or turn every other arm into a trap.
    fn thin_match(&mut self, scrutinee: &mut MirExpr, arms: &mut [MirArm]) -> Result<Plan, String> {
        let src = self.thin_source(scrutinee);
        let tag = src.as_ref().map(|u| u.tag).or_else(|| known_tag(scrutinee, &self.facts.plan.only, &self.locals.known));
        let Some(t) = tag else {
            self.thin_expr(scrutinee);
            for a in arms.iter_mut() {
                self.thin_block(&mut a.body)?;
            }
            return Ok(Plan::Keep);
        };
        let live = live_arm(arms, t);
        let wild = live.and_then(|k| arms.get(k)).is_some_and(|a| a.pattern == MirPattern::Wildcard);
        if src.is_some() || (wild && matches!(scrutinee.kind, MirExprKind::Call { .. } | MirExprKind::Local(_))) {
            for (j, a) in arms.iter().enumerate() {
                if Some(j) != live {
                    self.tr.delete_stmts(&a.body);
                    self.edits.dead_arms += 1;
                }
            }
            if let Some(a) = live.and_then(|k| arms.get_mut(k)) {
                self.thin_block(&mut a.body)?;
            }
            for c in expr_children_mut(scrutinee) {
                self.thin_expr(c);
            }
            if let Some(u) = &src {
                scrutinee.ty = u.payload.clone();
            }
            self.edits.changed = true;
            return Ok(Plan::Splice { arm: live, unbox: src });
        }
        self.thin_expr(scrutinee);
        for (j, a) in arms.iter_mut().enumerate() {
            if Some(j) == live {
                self.thin_block(&mut a.body)?;
            } else if !vt_trivial(&a.body) {
                self.tr.delete_stmts(&a.body);
                a.body = vec![self.tr.trap()];
                if let MirPattern::Variant { bindings, .. } = &mut a.pattern {
                    bindings.clear();
                }
                self.edits.dead_arms += 1;
                self.edits.changed = true;
            }
        }
        Ok(Plan::Keep)
    }

    // @sace-calls vt_take_payload
    // @sace-calls thin_bare
    // @sace-calls thin_expr
    // @sace-calls vt_inert
    /// A `return e`: `true` when it is a proved-dead variant whose payload is [`vt_inert`] (the
    /// caller replaces it by a trap). A payload that may trap, diverge or have effects can run
    /// before the dead `return`, so that `return` is kept exactly as it is.
    fn thin_return(&mut self, e: &mut MirExpr) -> Result<bool, String> {
        let tag = match &e.kind {
            MirExprKind::Variant { tag, .. } => Some(*tag),
            _ => None,
        };
        if let (Some(t), Some(live)) = (tag, self.proved)
            && t != live
            && vt_inert(e)
        {
            self.tr.delete_expr(e);
            self.edits.dead_returns += 1;
            self.edits.changed = true;
            return Ok(true);
        }
        let Some(u) = self.own.clone() else {
            self.thin_expr(e);
            return Ok(false);
        };
        if tag == Some(u.tag) {
            let mut v = vt_take_payload(e, &u).ok_or_else(|| format!("`{}`: a returned `{}` without its one payload", self.name, u.choice))?;
            self.thin_expr(&mut v);
            *e = v;
            self.edits.changed = true;
            return Ok(false);
        }
        if self.thin_bare(e, &u) {
            return Ok(false);
        }
        Err(format!("`{}`: a return the unboxing cannot rewrite", self.name))
    }

    // @sace-calls thin_bare
    // @sace-calls thin_expr
    /// `let name: ty = value`: an unboxed local binds its bare payload.
    fn thin_let(&mut self, name: &str, ty: &mut MirType, value: &mut MirExpr) -> Result<(), String> {
        let Some(u) = self.locals.unbox.get(name).cloned() else {
            self.thin_expr(value);
            return Ok(());
        };
        if matches!(value.kind, MirExprKind::Variant { .. }) {
            let mut v = vt_take_payload(value, &u).ok_or_else(|| format!("`{}`: local `{name}` without its one payload", self.name))?;
            self.thin_expr(&mut v);
            *value = v;
        } else if !self.thin_bare(value, &u) {
            return Err(format!("`{}`: local `{name}` the unboxing cannot rewrite", self.name));
        }
        *ty = u.payload;
        self.edits.changed = true;
        Ok(())
    }

    // @sace-calls thin_source
    /// Any other use: a call of an unboxed function or an unboxed local is re-wrapped in its
    /// variant (children first, in evaluation order).
    fn thin_expr(&mut self, e: &mut MirExpr) {
        for c in expr_children_mut(e) {
            self.thin_expr(c);
        }
        if let Some(u) = self.thin_source(e) {
            e.ty = u.payload.clone();
            let inner = std::mem::replace(e, MirExpr::new(MirType::Unit, MirExprKind::Zero));
            let kind = MirExprKind::Variant { choice: u.choice.clone(), tag: u.tag, fields: vec![(u.field, inner)] };
            *e = MirExpr::new(MirType::Choice(u.choice), kind);
            self.edits.changed = true;
        }
    }

    /// The statements replacing a spliced `match`: the live arm's bindings bound to the bare
    /// scrutinee (or the scrutinee evaluated once for its effects), then the arm's body.
    fn thin_splice(&mut self, stmt: MirStmt, arm: Option<usize>, unbox: Option<&Unbox>) -> Result<Vec<MirStmt>, String> {
        let MirStmt::Match { scrutinee, mut arms } = stmt else { return Err(format!("`{}`: spliced statement is not a `match`", self.name)) };
        let kept = arm.filter(|&k| k < arms.len()).map(|k| arms.swap_remove(k));
        let bindings = match kept.as_ref().map(|a| &a.pattern) {
            Some(MirPattern::Variant { bindings, .. }) => bindings.clone(),
            _ => Vec::new(),
        };
        let mut out = Vec::new();
        match (unbox, bindings.as_slice()) {
            (Some(u), [b]) if b.field == u.field && b.ty == u.payload => out.push(MirStmt::Let { name: b.local.clone(), ty: b.ty.clone(), value: scrutinee }),
            (Some(u), bs) if !bs.is_empty() => {
                let tmp = self.names.fresh("$vthin.v");
                out.push(MirStmt::Let { name: tmp.clone(), ty: u.payload.clone(), value: scrutinee });
                for b in bs {
                    if b.field != u.field || b.ty != u.payload {
                        return Err(format!("`{}`: a binding the unboxing cannot rewrite", self.name));
                    }
                    out.push(MirStmt::Let { name: b.local.clone(), ty: b.ty.clone(), value: MirExpr::new(u.payload.clone(), MirExprKind::Local(tmp.clone())) });
                }
            }
            (None, bs) if !bs.is_empty() => return Err(format!("`{}`: a boxed splice with bindings", self.name)),
            (Some(_), _) if matches!(scrutinee.kind, MirExprKind::Call { .. }) => out.push(MirStmt::Expr(scrutinee)),
            (None, _) if matches!(scrutinee.kind, MirExprKind::Call { .. }) => {
                let tmp = self.names.fresh("$vthin.d");
                out.push(MirStmt::Let { name: tmp, ty: scrutinee.ty.clone(), value: scrutinee });
            }
            _ => {}
        }
        if let Some(a) = kept {
            out.extend(a.body);
        }
        Ok(out)
    }
}

/// `true` when evaluating `e` is pure, terminating and trap-free: literals (never `Decimal`),
/// locals, field reads, aggregates of such, comparisons, logic and bitwise ops (no shifts), `not`
/// / `~`, bit counts and wrapping arithmetic. Anything else (a call, runtime builtin, view, box
/// op, checked arithmetic or shift, negation, cast, indexed read, rotate, float intrinsic) may
/// trap, diverge or have effects, fail-closed.
pub(super) fn vt_inert(e: &MirExpr) -> bool {
    use sal_core::ast::{BinOp, UnaryOp};
    let shallow = match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::Zero | MirExprKind::Local(_)
        | MirExprKind::Field { .. } | MirExprKind::Record { .. } | MirExprKind::Variant { .. } | MirExprKind::ArrayLit(_)
        | MirExprKind::BitCount(..) | MirExprKind::Wrapping { .. } => true,
        MirExprKind::Unary { op, .. } => matches!(op, UnaryOp::Not | UnaryOp::BitNot),
        MirExprKind::Binary { op, .. } => matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::And | BinOp::Or | BinOp::Implies | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor),
        _ => false,
    };
    shallow && crate::mir::refs::expr_children(e).into_iter().all(vt_inert)
}

/// The one payload of variant literal `e` of `u`'s choice and tag, moved out.
fn vt_take_payload(e: &mut MirExpr, u: &Unbox) -> Option<MirExpr> {
    match &mut e.kind {
        MirExprKind::Variant { choice, tag, fields } if *choice == u.choice && *tag == u.tag && fields.len() == 1 && fields.first().is_some_and(|f| f.0 == u.field) => {
            fields.pop().map(|(_, v)| v)
        }
        _ => None,
    }
}

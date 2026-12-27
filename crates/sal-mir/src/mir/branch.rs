//! Expression-valued `if` / `match`, lazy `&&` / `||`, and evaluation-order-preserving spills.
//!
//! A branch expression becomes preamble statements: a fresh `let $br: T` followed by a
//! structured `If` / `Match` whose non-diverging branches end in `$br = <tail>`; the expression
//! itself is then just `$br`. When every branch diverges (`return` / `break` / `continue`) only
//! the `If` / `Match` is emitted and the dead remainder is skipped by `lowered_ends`.
//!
//! Because preambles run before the statement that uses them, any operand lowered *earlier*
//! than a preamble-producing sibling is first spilled into a `$t` temporary at the preamble's
//! start ([`FnLower::spill_exprs`]), so left-to-right evaluation order is preserved. A `&&` /
//! `||` right operand that needs a preamble is guarded by an `If` and never runs eagerly.

use super::lower::{FnLower, not};
use super::stmt::{choice_of, lowered_ends};
use super::secret_scrub::{SecretQual, scrub_plan};
use super::{MirArm, MirError, MirExpr, MirExprKind, MirPlace, MirStmt, MirType, ScalarRepr};
use sal_core::ast::{BinOp, Expr, Stmt};
use std::collections::BTreeMap;

/// Live branch result: the lowered tail and, for an untyped literal tail, its source (re-typed
/// against the joined branch type, which is always safe because literals reference no locals).
struct BranchValue<'e> {
    value: MirExpr,
    literal: Option<&'e Expr>,
}

/// Lowered branch body and its value (`None` when the branch diverges).
type Branch<'e> = (Vec<MirStmt>, Option<BranchValue<'e>>);

/// Values that cannot change between their lowering point and a later preamble: constants and
/// compiler temporaries (`$`-prefixed locals are written once, before any read).
fn is_stable(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero => true,
        MirExprKind::Local(name) => name.starts_with('$'),
        _ => false,
    }
}

/// Placeholder for an expression whose preamble already diverged (it is never evaluated).
pub(super) fn dead_value(hint: Option<&MirType>) -> MirExpr {
    MirExpr::new(hint.cloned().unwrap_or(MirType::Unit), MirExprKind::Zero)
}

// @sace-calls not
/// `e` as a canonical `0` / `1` Bool.
pub(super) fn truth(e: MirExpr) -> MirExpr {
    if e.ty == MirType::Bool { e } else { not(not(e)) }
}

impl FnLower<'_, '_> {
    // @sace-calls is_stable
    // @sace-calls spill_stmt
    /// Spill every unstable value in `vals` (all lowered before the preamble starting at `mark`)
    /// into `$t` temporaries inserted at `mark`, in order (borrowed owning values are deep-cloned,
    /// see [`Self::spill_stmt`]). No-op if nothing was emitted.
    pub(super) fn spill_exprs<'x>(&mut self, mark: usize, vals: impl IntoIterator<Item = &'x mut MirExpr>) {
        if self.pre.len() == mark {
            return;
        }
        let mut at = mark;
        for v in vals {
            if is_stable(v) {
                continue;
            }
            let name = self.fresh("$t");
            let ty = v.ty.clone();
            let value = std::mem::replace(v, MirExpr::new(ty, MirExprKind::Local(name.clone())));
            let stmt = self.spill_stmt(&name, value);
            self.pre.insert(at, stmt);
            at += 1;
        }
    }

    // @sace-calls spill_exprs
    /// Single-value [`Self::spill_exprs`].
    pub(super) fn spill_at(&mut self, mark: usize, mut e: MirExpr) -> MirExpr {
        self.spill_exprs(mark, std::iter::once(&mut e));
        e
    }

    // @sace-calls is_stable
    // @sace-calls spill_stmt
    /// Bind `e` to a `$t` temporary (at the end of the preamble) unless it is already stable.
    pub(super) fn spill_value(&mut self, e: MirExpr) -> MirExpr {
        if is_stable(&e) {
            return e;
        }
        let name = self.fresh("$t");
        let ty = e.ty.clone();
        let stmt = self.spill_stmt(&name, e);
        self.pre.push(stmt);
        MirExpr::new(ty, MirExprKind::Local(name))
    }

    // @sace-calls branch_stmts
    /// Lower an `Expr::If` / `Expr::Match` into preamble statements; returns the result value.
    pub(super) fn lower_branch_expr(&mut self, e: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let outer = std::mem::take(&mut self.pre);
        let res = self.branch_stmts(e, hint);
        let stmts = std::mem::replace(&mut self.pre, outer);
        self.pre.extend(stmts);
        res
    }

    // @sace-calls choice_of
    // @sace-calls lower_pattern
    // @sace-calls own_bindings
    // @sace-calls drops_above
    // @sace-calls discard_scope
    // @sace-calls read_value
    // @sace-calls lower_cond
    // @sace-calls value_body
    // @sace-calls join
    // @sace-calls dead_value
    // @sace-calls lowered_ends
    fn branch_stmts(&mut self, e: &Expr, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        match e {
            Expr::If { cond, then_body, else_body, .. } => {
                let cond = self.lower_cond(cond)?;
                if lowered_ends(&self.pre) {
                    return Ok(dead_value(hint));
                }
                let head = std::mem::take(&mut self.pre);
                let mut branches = vec![self.value_body(then_body, hint)?, self.value_body(else_body, hint)?];
                let (decl, value) = self.join(&mut branches, hint)?;
                let mut bodies = branches.into_iter().map(|(b, _)| b);
                let (then_body, else_body) = (bodies.next().unwrap_or_default(), bodies.next().unwrap_or_default());
                self.pre = head;
                self.pre.extend(decl);
                self.pre.push(MirStmt::If { cond, then_body, else_body });
                Ok(value)
            }
            Expr::IfLet { .. } => return self.err("`if let` expression must be lowered before MIR"),
            Expr::Match { scrutinee, arms, .. } => {
                let scrutinee = self.lower_expr(scrutinee, None)?;
                let scrutinee = self.read_value(scrutinee);
                if lowered_ends(&self.pre) {
                    return Ok(dead_value(hint));
                }
                let head = std::mem::take(&mut self.pre);
                let m = self.m;
                let choice = choice_of(&m.tys, &scrutinee.ty);
                let (mut patterns, mut branches, mut exits) = (Vec::new(), Vec::new(), Vec::new());
                for arm in arms {
                    self.scopes.push(BTreeMap::new());
                    let res = self.lower_pattern(&arm.pattern, choice).and_then(|p| {
                        self.own_bindings(&p);
                        self.value_body(&arm.body, hint).map(|b| (p, b))
                    });
                    // Secret payload bindings are scrubbed after the arm stores its value.
                    exits.push(self.drops_above(self.scopes.len().saturating_sub(1)));
                    self.discard_scope();
                    let (pattern, branch) = res?;
                    let wildcard = pattern == super::MirPattern::Wildcard;
                    patterns.push(pattern);
                    branches.push(branch);
                    if wildcard {
                        break;
                    }
                }
                let (decl, value) = self.join(&mut branches, hint)?;
                let arms = patterns.into_iter().zip(branches).zip(exits).map(|((pattern, (mut body, _)), mut drops)| {
                    if !lowered_ends(&body) {
                        body.append(&mut drops);
                    }
                    MirArm { pattern, body }
                });
                let arms = arms.collect();
                self.pre = head;
                self.pre.extend(decl);
                self.pre.push(MirStmt::Match { scrutinee, arms });
                Ok(value)
            }
            _ => self.err("expected an `if` / `match` expression"),
        }
    }

    // @sace-calls value_tail
    // @sace-calls settle_tail
    // @sace-calls close_scope
    /// Lower one branch in its own scope: leading statements, then the value tail (settled
    /// before the scope's owned locals are dropped).
    fn value_body<'e>(&mut self, body: &'e [Stmt], hint: Option<&MirType>) -> Result<Branch<'e>, MirError> {
        self.scopes.push(BTreeMap::new());
        let outer = std::mem::take(&mut self.hoisted);
        let mut out = Vec::new();
        let res = self.value_tail(body, hint, &mut out).map(|tail| tail.map(|v| self.settle_tail(body, v, &mut out)));
        self.hoisted = outer;
        self.close_scope(&mut out);
        Ok((out, res?))
    }

    // @sace-calls last_use
    // @sace-calls drops_above
    // @sace-calls park
    // @sace-calls expr_qual
    // @sace-calls secret_bind
    /// An owning tail becomes an owned value (moving a local of this branch); any tail that
    /// may read storage about to be dropped is parked in a `$bv` temporary first, qualified
    /// like the value it copies (`join` scrubs a secret `$bv` once `$br` holds the value).
    fn settle_tail<'e>(&mut self, body: &[Stmt], mut tail: BranchValue<'e>, out: &mut Vec<MirStmt>) -> BranchValue<'e> {
        if tail.literal.is_some() {
            return tail;
        }
        let base = self.scopes.len().saturating_sub(1);
        if let Some(Stmt::Expr { expr, .. }) = body.last() {
            tail.value = self.last_use(expr, tail.value, base);
        }
        self.flush(out);
        if !self.drops_above(base).is_empty() {
            let qual = self.expr_qual(&tail.value);
            tail.value = self.park("$bv", tail.value, out);
            if let MirExprKind::Local(name) = &tail.value.kind
                && name.starts_with("$bv")
            {
                self.secret_bind(name, qual);
            }
        }
        tail
    }

    // @sace-calls lowered_ends
    // @sace-calls flush
    // @sace-calls lower_stmts_into
    // @sace-calls span_mark
    fn value_tail<'e>(&mut self, body: &'e [Stmt], hint: Option<&MirType>, out: &mut Vec<MirStmt>) -> Result<Option<BranchValue<'e>>, MirError> {
        let Some((tail, init)) = body.split_last() else {
            return self.err("a branch of an `if`/`match` expression must produce a value");
        };
        self.lower_stmts_into(init, out)?;
        if lowered_ends(out) {
            return Ok(None);
        }
        let Stmt::Expr { expr, .. } = tail else {
            self.lower_stmts_into(std::slice::from_ref(tail), out)?;
            if !lowered_ends(out) {
                return self.err("a branch of an `if`/`match` expression must end with a value or diverge");
            }
            return Ok(None);
        };
        // The value tail is a source statement too: its span covers the value's preamble and the join.
        self.span_mark(tail.span(), out);
        let value = self.lower_expr(expr, hint)?;
        self.flush(out);
        if lowered_ends(out) {
            return Ok(None);
        }
        Ok(Some(BranchValue { value, literal: expr.is_untyped_numeric().then_some(expr) }))
    }

    // @sace-calls dead_value
    // @sace-calls hoist_owned
    // @sace-calls expr_qual
    // @sace-calls local_qual
    // @sace-calls scrub_plan
    /// Join live branch values into one `$br` local (an owned single-use temporary when it
    /// holds `Own` boxes; owned, so scrubbed with its scope, when it holds secret storage);
    /// all-diverging branches yield a dead value. A secret `$bv` tail is scrubbed right after
    /// `$br` copies it.
    fn join(&mut self, branches: &mut [Branch<'_>], hint: Option<&MirType>) -> Result<(Option<MirStmt>, MirExpr), MirError> {
        let typed = branches.iter().filter_map(|(_, v)| v.as_ref()).find(|v| v.literal.is_none());
        let typed = typed.or_else(|| branches.iter().find_map(|(_, v)| v.as_ref()));
        let Some((ty, qual)) = typed.map(|v| (v.value.ty.clone(), self.expr_qual(&v.value))) else {
            return Ok((None, dead_value(hint)));
        };
        let secret = branches.iter().filter_map(|(_, v)| v.as_ref()).map(|v| self.expr_qual(&v.value)).find(SecretQual::has_secret);
        let qual = secret.unwrap_or(qual);
        let name = self.fresh("$br");
        let owning = self.owning(&ty);
        let place = MirPlace { local: name.clone(), fields: Vec::new(), ty: ty.clone() };
        for (body, slot) in branches.iter_mut() {
            let Some(v) = slot.take() else { continue };
            let value = match v.literal {
                Some(lit) if v.value.ty != ty => self.lower_expr(lit, Some(&ty))?,
                _ => v.value,
            };
            if value.ty != ty {
                return self.err(format!("`if`/`match` expression branches have mismatched types: {ty:?} and {:?}", value.ty));
            }
            let parked = match &value.kind {
                MirExprKind::Local(n) if n.starts_with("$bv") && !owning => {
                    let q = self.local_qual(n);
                    scrub_plan(&self.m.tys, &ty, q).is_some().then(|| MirPlace { local: n.clone(), fields: Vec::new(), ty: ty.clone() })
                }
                _ => None,
            };
            body.push(MirStmt::Assign { place: place.clone(), value });
            body.extend(parked.map(MirStmt::Drop));
        }
        if owning || scrub_plan(&self.m.tys, &ty, &qual).is_some() {
            self.hoist_owned(&name, &ty, qual);
            if owning {
                self.temps.insert(name.clone());
            }
            return Ok((None, MirExpr::new(ty, MirExprKind::Local(name))));
        }
        let decl = MirStmt::Let { name: name.clone(), ty: ty.clone(), value: MirExpr::new(ty.clone(), MirExprKind::Zero) };
        Ok((Some(decl), MirExpr::new(ty, MirExprKind::Local(name))))
    }

    // @sace-calls truth
    // @sace-calls lowered_ends
    // @sace-calls not
    // @sace-calls dead_value
    /// `&&` / `||`. A right operand needing preamble statements is lowered as
    /// `let $sc = lhs; if $sc (or `not $sc`) { <rhs preamble>; $sc = rhs }`, so it never runs
    /// eagerly; otherwise the backend's short-circuit `Binary` is kept.
    pub(super) fn lower_logical(&mut self, op: BinOp, lhs: &Expr, rhs: &Expr) -> Result<MirExpr, MirError> {
        let l = self.lower_expr(lhs, None)?;
        if lowered_ends(&self.pre) {
            return Ok(dead_value(Some(&MirType::Bool)));
        }
        let outer = std::mem::take(&mut self.pre);
        let r = self.lower_expr(rhs, None);
        let rhs_pre = std::mem::replace(&mut self.pre, outer);
        let r = r?;
        if l.ty.scalar_repr() != Some(ScalarRepr::I64) || r.ty.scalar_repr() != Some(ScalarRepr::I64) {
            return self.err(format!("logical `{op}` operands must be Bool/Int"));
        }
        if rhs_pre.is_empty() {
            return Ok(MirExpr::new(MirType::Bool, MirExprKind::Binary { op, lhs: Box::new(l), rhs: Box::new(r) }));
        }
        let name = self.fresh("$sc");
        let flag = MirExpr::new(MirType::Bool, MirExprKind::Local(name.clone()));
        self.pre.push(MirStmt::Let { name: name.clone(), ty: MirType::Bool, value: truth(l) });
        let cond = if op == BinOp::And { flag.clone() } else { not(flag.clone()) };
        let mut then_body = rhs_pre;
        if !lowered_ends(&then_body) {
            let place = MirPlace { local: name, fields: Vec::new(), ty: MirType::Bool };
            then_body.push(MirStmt::Assign { place, value: truth(r) });
        }
        self.pre.push(MirStmt::If { cond, then_body, else_body: Vec::new() });
        Ok(flag)
    }
}

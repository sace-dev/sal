//! Statement-level `SAL-MIR` lowering: blocks with lexical scopes, assignments, structured
//! `If` / `While` / `ForRange` with `Break` / `Continue`, and `Match` arms with variant payload
//! bindings. Expression preambles (`if` / `match` expressions, lazy `&&` / `||`, `assert*`,
//! `arraySet`) are flushed in evaluation order right before the statement that uses them.
//! Scope exits (`break` / `continue` / block ends) release owned locals (see `scope`).

use super::lower::{FnLower, not};
use super::scope::var_uses;
use super::refs::{MatchEnds, block_terminates};
use super::{MirArm, MirBinding, MirChoice, MirError, MirExpr, MirExprKind, MirModule, MirPattern, MirPlace, MirStmt, MirType, ScalarRepr};
use sal_core::ast::{Expr, MatchArm, Pattern, Span, Stmt};
use std::collections::BTreeMap;

/// Drop the `-g` span marker at index `mark` of `out` when nothing was lowered after it.
pub(super) fn drop_lone_mark(mark: Option<usize>, out: &mut Vec<MirStmt>) {
    if mark.is_some_and(|at| at + 1 == out.len()) {
        out.pop();
    }
}

/// `true` if control never falls off the end of freshly lowered `stmts`. Checked matches are
/// always exhaustive, so a match whose arms all end is itself an end (unlike hand-built MIR).
pub(super) fn lowered_ends(stmts: &[MirStmt]) -> bool {
    block_terminates(MatchEnds::Checked, stmts)
}

/// Choice layout of a scrutinee type (`None` for scalars).
pub(super) fn choice_of<'x>(tys: &'x MirModule, ty: &MirType) -> Option<&'x MirChoice> {
    match ty {
        MirType::Choice(c) => tys.choices.get(c),
        _ => None,
    }
}

impl FnLower<'_, '_> {
    // @sace-calls lower_stmts_into
    // @sace-calls close_scope
    /// Lower a nested block in its own scope (its owned locals are dropped at its end).
    pub(super) fn lower_block(&mut self, stmts: &[Stmt]) -> Result<Vec<MirStmt>, MirError> {
        self.scopes.push(BTreeMap::new());
        let mut out = Vec::new();
        let res = self.lower_stmts_into(stmts, &mut out);
        self.close_scope(&mut out);
        res.map(|()| out)
    }

    /// Move pending owned-temporary declarations, then the expression preamble, into `out`.
    pub(super) fn flush(&mut self, out: &mut Vec<MirStmt>) {
        out.append(&mut self.hoisted);
        out.append(&mut self.pre);
    }

    // @sace-calls span_marker
    /// With `-g`, put the span marker of source `span` at the end of `out` and return its index
    /// there (see `crate::debug_map`: it never ends a block that does not end anyway).
    pub(super) fn span_mark(&mut self, span: Span, out: &mut Vec<MirStmt>) -> Option<usize> {
        let marks = self.marks.as_mut().filter(|_| span.line > 0)?;
        out.push(crate::debug_map::span_marker(marks.len()));
        marks.push(Some(span));
        Some(out.len() - 1)
    }

    // @sace-calls lowered_ends
    // @sace-calls lower_stmt
    // @sace-calls span_mark
    // @sace-calls drop_lone_mark
    /// Lower `stmts` into `out` (pending outer temporary declarations stay with their statement),
    /// each after its `-g` span marker (dropped again when it lowers to nothing).
    pub(super) fn lower_stmts_into(&mut self, stmts: &[Stmt], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let outer = std::mem::take(&mut self.hoisted);
        let mut res = Ok(());
        for stmt in stmts {
            if lowered_ends(out) {
                break;
            }
            let mark = self.span_mark(stmt.span(), out);
            res = self.lower_stmt(stmt, out);
            drop_lone_mark(mark, out);
            if res.is_err() {
                break;
            }
        }
        self.hoisted = outer;
        res
    }

    // @sace-calls lowered_ends
    // @sace-calls flush
    // @sace-calls lower_cond
    // @sace-calls lower_match
    // @sace-calls lower_loop
    // @sace-calls owned_value
    // @sace-calls own_local
    // @sace-calls lower_assign
    // @sace-calls read_value
    // @sace-calls drops_above
    // @sace-calls expr_qual
    // @sace-calls qual
    // @sace-calls secret_bind
    // @sace-calls secret_join
    // @sace-calls secret_box_value
    // @sace-calls destructure_move
    fn lower_stmt(&mut self, stmt: &Stmt, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        match stmt {
            Stmt::Let { name, ty, value, .. } => {
                let hint = ty.as_ref().map(|t| self.m.resolve(t));
                let v = self.lower_expr(value, hint.as_ref())?;
                let qual = ty.as_ref().map_or_else(|| self.expr_qual(&v), |t| self.m.qual(t));
                let mir_ty = match hint {
                    Some(h) if !v.ty.is_aggregate() || h == v.ty => {
                        if !h.same_layout(&v.ty) {
                            return self.err(format!("let `{name}` type mismatch: expected {h:?}, got {:?}", v.ty));
                        }
                        h
                    }
                    _ => v.ty.clone(),
                };
                self.secret_join(&v, &qual);
                let v = self.secret_box_value(v, &qual);
                let v = self.destructure_move(name, value, v);
                let v = self.owned_value(v);
                self.flush(out);
                if !lowered_ends(out) {
                    let mir_name = self.bind(name, mir_ty.clone());
                    self.secret_bind(&mir_name, qual);
                    self.own_local(&mir_name, &mir_ty);
                    out.push(MirStmt::Let { name: mir_name.clone(), ty: mir_ty.clone(), value: v });
                    // @sace-calls finish_let_alias
                    self.finish_let_alias(&mir_name, &mir_ty, ty.as_ref(), value, out)?;
                }
            }
            Stmt::Assign { target, value, .. } => self.lower_assign(target, value, out)?,
            Stmt::If { cond, then_body, else_body, .. } => {
                let cond = self.lower_cond(cond)?;
                self.flush(out);
                if lowered_ends(out) {
                    return Ok(());
                }
                let then_body = self.lower_block(then_body)?;
                let else_body = self.lower_block(else_body)?;
                out.push(MirStmt::If { cond, then_body, else_body });
            }
            Stmt::Defer { .. } => {}
            Stmt::Unsafe { body, .. } => { let lowered = self.lower_block(body)?; out.extend(lowered); }
            Stmt::While { .. } | Stmt::ForRange { .. } => self.lower_loop(stmt, out)?,
            Stmt::Fiber(_) => return self.err("`scope`, `spawn` and `select` need `sal3`"),
            Stmt::IfLet { .. } => return self.err("`if let` must be lowered before MIR"),
            Stmt::ForEach { .. } => return self.err("`for ... in` collection loops must be lowered before MIR"),
            Stmt::Break(_) | Stmt::Continue(_) => {
                if let Some(&base) = self.loop_depths.last() {
                    out.extend(self.drops_above(base));
                }
                out.push(if matches!(stmt, Stmt::Break(_)) { MirStmt::Break } else { MirStmt::Continue });
            }
            Stmt::Match { scrutinee, arms, .. } => self.lower_match(scrutinee, arms, out)?,
            Stmt::Return { value, .. } => self.lower_return(value.as_ref(), out)?,
            Stmt::Expr { expr, .. } => {
                let e = self.lower_expr(expr, None)?;
                let e = self.read_value(e);
                self.flush(out);
                if !lowered_ends(out) && !matches!(e.kind, MirExprKind::Zero | MirExprKind::Local(_)) {
                    out.push(MirStmt::Expr(e));
                }
            }
        }
        Ok(())
    }

    // @sace-calls is_owned
    // @sace-calls move_local
    // @sace-calls hoist_owned
    // @sace-calls expr_qual
    /// A destructuring move `let R(f) = take r` (parsed as `$takeN = r`, then `f = $takeN.f`)
    /// moves its `Own` holders instead of deep-cloning them: `r` itself into `$takeN`, then each
    /// projected field into a single-use temporary, zeroing it in `$takeN` (its `Drop` skips it).
    fn destructure_move(&mut self, name: &str, value: &Expr, v: MirExpr) -> MirExpr {
        let from_take = |e: &Expr| matches!(e, Expr::Var(n, _) if n.starts_with("$take"));
        match (value, &v.kind) {
            _ if !self.owning(&v.ty) => v,
            (Expr::Var(..), MirExprKind::Local(src)) if name.starts_with("$take") && self.is_owned(src) => {
                let src = src.clone();
                self.move_local(&src, &v.ty)
            }
            (Expr::FieldAccess { base, .. }, MirExprKind::Field { base: root, field }) if from_take(base) => {
                let (MirExprKind::Local(root), ty) = (&root.kind, v.ty.clone()) else { return v };
                if !self.is_owned(root) {
                    return v;
                }
                let (place, mv) = (MirPlace { local: root.clone(), fields: vec![field.clone()], ty: ty.clone() }, self.fresh("$mv"));
                self.hoist_owned(&mv, &ty, self.expr_qual(&v));
                self.temps.insert(mv.clone());
                self.pre.push(MirStmt::Assign { place: MirPlace { local: mv.clone(), fields: Vec::new(), ty: ty.clone() }, value: v });
                self.pre.push(MirStmt::Assign { place, value: MirExpr::new(ty.clone(), MirExprKind::Zero) });
                MirExpr::new(ty, MirExprKind::Local(mv))
            }
            _ => v,
        }
    }

    // @sace-calls spill_at
    // @sace-calls flush
    // @sace-calls lower_stmts_into
    // @sace-calls lower_while
    // @sace-calls discard_scope
    // @sace-calls close_scope
    /// `While` (a condition preamble is re-run every iteration inside the body) and `ForRange`
    /// (bounds typed like the checker: an untyped literal bound takes its sibling's type). A
    /// condition or bound that always diverges runs once and the dead loop is dropped.
    fn lower_loop(&mut self, stmt: &Stmt, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        if let Stmt::While { cond, body, .. } = stmt {
            self.loop_depths.push(self.scopes.len());
            self.scopes.push(BTreeMap::new());
            let res = self.lower_while(cond, body, out);
            self.discard_scope();
            self.loop_depths.pop();
            return res;
        }
        let Stmt::ForRange { var, start, end, body, .. } = stmt else {
            return self.err("expected a loop statement");
        };
        let swap = start.is_untyped_numeric() && !end.is_untyped_numeric();
        let (first, second) = if swap { (end, start) } else { (start, end) };
        let x = self.lower_expr(first, None)?;
        if lowered_ends(&self.pre) {
            self.flush(out);
            return Ok(());
        }
        let mark = self.pre.len();
        let y = self.lower_expr(second, Some(&x.ty))?;
        if lowered_ends(&self.pre) {
            self.flush(out);
            return Ok(());
        }
        let x = self.spill_at(mark, x);
        let (start, end) = if swap { (y, x) } else { (x, y) };
        let ty = start.ty.clone();
        if !matches!(ty, MirType::Int(_)) || end.ty != ty {
            return self.err(format!("`for` range bounds must share one integer type, got {ty:?} and {:?}", end.ty));
        }
        self.flush(out);
        self.loop_depths.push(self.scopes.len());
        self.scopes.push(BTreeMap::new());
        let var = self.bind(var, ty.clone());
        let mut lowered = Vec::new();
        // @sace-calls lower_clauses
        let body = self.lower_clauses(body, out, &mut lowered, &mut Vec::new())?;
        let res = self.lower_stmts_into(body, &mut lowered);
        self.close_scope(&mut lowered);
        self.loop_depths.pop();
        res?;
        out.push(MirStmt::ForRange { var, ty, start, end, body: lowered });
        Ok(())
    }

    // @sace-calls lower_cond
    // @sace-calls lowered_ends
    // @sace-calls flush
    // @sace-calls lower_block
    // @sace-calls drops_above
    // @sace-calls not
    /// `while cond body` inside its own (already pushed) condition scope: owned condition
    /// temporaries are dropped before the exit `break` and at the end of every iteration.
    fn lower_while(&mut self, cond: &Expr, body: &[Stmt], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let mut checks = Vec::new();
        let mut measures = Vec::new();
        let body = self.lower_clauses(body, out, &mut checks, &mut measures)?;
        let cond = self.lower_cond(cond)?;
        if lowered_ends(&self.pre) {
            self.flush(out);
            return Ok(());
        }
        let cond = if checks.is_empty() && measures.is_empty() {
            cond
        } else {
            let name = self.fresh("$guard");
            self.pre.push(MirStmt::Let { name: name.clone(), ty: MirType::Bool, value: cond });
            MirExpr::new(MirType::Bool, MirExprKind::Local(name))
        };
        let mut cond_pre = checks;
        cond_pre.append(&mut self.hoisted);
        cond_pre.append(&mut self.pre);
        let mut body = self.lower_block(body)?;
        if cond_pre.is_empty() {
            out.push(MirStmt::While { cond, body });
            return Ok(());
        }
        let cond_drops = self.drops_above(self.scopes.len().saturating_sub(1));
        let mut exit = cond_drops.clone();
        exit.push(MirStmt::Break);
        let mut full = cond_pre;
        full.push(MirStmt::If { cond: not(cond), then_body: exit, else_body: Vec::new() });
        full.append(&mut measures);
        let ends = lowered_ends(&body);
        full.append(&mut body);
        if !ends {
            full.extend(cond_drops);
        }
        out.push(MirStmt::While { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(true)), body: full });
        Ok(())
    }

    // @sace-calls lower_place
    // @sace-calls var_uses
    // @sace-calls typed
    // @sace-calls owned_value
    // @sace-calls flush
    // @sace-calls lowered_ends
    /// `target = value`. Overwriting an owning place computes the new value first, then drops
    /// the old one; the target's single read inside `value` is its last use (a move).
    // @sace-calls target_qual
    // @sace-calls dropped
    // @sace-calls secret_place
    // @sace-calls secret_join
    // @sace-calls secret_box_value
    // @sace-calls secret_bind
    // @sace-calls owning
    // @sace-calls guard_assign_value
    fn lower_assign(&mut self, target: &Expr, value: &Expr, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let place = self.lower_place(target)?;
        if let Expr::Var(name, _) = target
            && var_uses(value, name) == 1
        {
            self.move_candidate = Some(place.local.clone());
        }
        let res = self.typed(value, &place.ty.clone(), "assignment");
        let qual = self.target_qual(&place);
        let mir_val = res.map(|v| {
            self.secret_join(&v, &qual);
            let v = self.secret_box_value(v, &qual);
            self.owned_value(v)
        });
        self.move_candidate = None;
        let value = self.guard_assign_value(target, &place, mir_val?, value)?;
        self.flush(out);
        if lowered_ends(out) {
            return Ok(());
        }
        if !self.dropped(&place.ty, &qual) {
            out.push(MirStmt::Assign { place, value });
            return Ok(());
        }
        self.secret_place(&place.local, &place.fields, qual.clone());
        let staged = self.fresh("$new");
        let ty = place.ty.clone();
        self.secret_bind(&staged, qual);
        out.push(MirStmt::Let { name: staged.clone(), ty: ty.clone(), value });
        out.push(MirStmt::Drop(place.clone()));
        out.push(MirStmt::Assign { place, value: MirExpr::new(ty.clone(), MirExprKind::Local(staged.clone())) });
        // The staged copy of a secret is scrubbed at once (an `Own` holder's boxes moved on).
        if !self.owning(&ty) {
            out.push(MirStmt::Drop(super::MirPlace { local: staged, fields: Vec::new(), ty }));
        }
        Ok(())
    }

    // @sace-calls lowered_ends
    /// A `Bool` / `Int` condition (lowered against a `Bool` hint so an all-diverging `if` /
    /// `match` condition is a dead `Bool`; callers stop once its preamble has ended).
    pub(super) fn lower_cond(&mut self, cond: &Expr) -> Result<MirExpr, MirError> {
        let c = self.lower_expr(cond, Some(&MirType::Bool))?;
        if lowered_ends(&self.pre) {
            return Ok(MirExpr::new(MirType::Bool, MirExprKind::Zero));
        }
        if c.ty.scalar_repr() != Some(ScalarRepr::I64) {
            return self.err(format!("condition must evaluate to Bool/Int, got {:?}", c.ty));
        }
        Ok(c)
    }

    // @sace-calls choice_of
    // @sace-calls flush
    // @sace-calls lower_arm
    // @sace-calls read_value
    fn lower_match(&mut self, scrutinee: &Expr, arms: &[MatchArm], out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let scrutinee = self.lower_expr(scrutinee, None)?;
        let scrutinee = self.read_value(scrutinee);
        self.flush(out);
        if lowered_ends(out) {
            return Ok(());
        }
        let m = self.m;
        let choice = choice_of(&m.tys, &scrutinee.ty);
        let mut mir_arms = Vec::with_capacity(arms.len());
        for arm in arms {
            let arm = self.lower_arm(arm, choice)?;
            let wildcard = arm.pattern == MirPattern::Wildcard;
            mir_arms.push(arm);
            if wildcard {
                break;
            }
        }
        out.push(MirStmt::Match { scrutinee, arms: mir_arms });
        Ok(())
    }

    // @sace-calls lower_pattern
    // @sace-calls own_bindings
    // @sace-calls lower_block
    // @sace-calls close_scope
    /// One statement `match` arm in its own scope: payload bindings, then the body; secret
    /// bindings are dropped when the arm ends.
    fn lower_arm(&mut self, arm: &MatchArm, choice: Option<&MirChoice>) -> Result<MirArm, MirError> {
        self.scopes.push(BTreeMap::new());
        let pattern = self.lower_pattern(&arm.pattern, choice);
        if let Ok(p) = &pattern {
            self.own_bindings(p);
        }
        let body = pattern.and_then(|p| self.lower_block(&arm.body).map(|b| (p, b)));
        let mut out = Vec::new();
        self.close_scope(&mut out);
        let (pattern, mut body) = body?;
        if !lowered_ends(&body) {
            body.append(&mut out);
        }
        Ok(MirArm { pattern, body })
    }

    /// Lower a pattern, binding variant payload locals in the current (arm) scope.
    // @sace-calls secret_bind
    // @sace-calls variant_field_qual
    pub(super) fn lower_pattern(&mut self, pattern: &Pattern, choice: Option<&MirChoice>) -> Result<MirPattern, MirError> {
        Ok(match pattern {
            Pattern::Wildcard => MirPattern::Wildcard,
            Pattern::Int(n) => MirPattern::Int(*n),
            Pattern::UInt128(n) => MirPattern::Int(n.cast_signed()),
            Pattern::Bool(b) => MirPattern::Bool(*b),
            Pattern::Variant { name, patterns } => {
                let Some(bindings) = Pattern::flat_variant_bindings(patterns) else { return self.err(format!("nested pattern in `{name}` not yet lowered")); };
                let Some(c) = choice else { return self.err(format!("variant pattern `{name}` on non-choice scrutinee")); };
                let Some((row, v)) = c.variants.iter().enumerate().find(|(_, v)| sal_core::ast::matches_variant(&c.name, &v.name, name)) else { return self.err(format!("unknown variant `{name}` for `{}`", c.name)); };
                if bindings.len() != v.fields.len() { return self.err(format!("pattern `{name}` binds {} field(s), expected {}", bindings.len(), v.fields.len())); }
                let mut out = Vec::with_capacity(bindings.len());
                for (i, (b, f)) in bindings.iter().zip(&v.fields).enumerate().filter(|(_, (b, _))| b.as_str() != "_") {
                    let local = self.bind(b, f.ty.clone());
                    self.secret_bind(&local, self.variant_field_qual(&c.name, row, i));
                    out.push(MirBinding { local, field: f.name.clone(), ty: f.ty.clone() });
                }
                MirPattern::Variant { name: v.name.clone(), tag: v.tag, bindings: out }
            }
            Pattern::Binding(_) | Pattern::Str(_) | Pattern::Range { .. } | Pattern::Or(_) => return self.err("extended match pattern not yet lowered"),
        })
    }
}

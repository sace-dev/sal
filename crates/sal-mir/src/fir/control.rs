//! Control flow of the `FIR` lowering: `if` / `match` joins and continuations, `for` folds,
//! and the statement scans that decide between them.

use super::expr::{Builder, Env};
use super::lower::{FnCx, Tail, internal, unsupported};
use super::{FirArm, FirBind, FirError, FirExpr, FirPattern};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirPattern, MirStmt, MirType};
use std::collections::BTreeSet;

impl FnCx<'_> {
    // @sace-calls fresh
    // @sace-calls mir_match_exhaustive
    /// `(pattern, body, MIR binding locals)` for each arm; a match that is not exhaustive
    /// ([`crate::mir::mir_match_exhaustive`]) gets an empty fall-through wildcard arm.
    #[allow(clippy::type_complexity)]
    pub(super) fn fir_arm_patterns<'m>(&mut self, scrut: &MirType, arms: &'m [crate::mir::MirArm]) -> Result<Vec<(FirPattern, &'m [MirStmt], Vec<(String, FirBind)>)>, FirError> {
        let mut out = Vec::new();
        for arm in arms {
            let (pattern, locals) = match &arm.pattern {
                MirPattern::Wildcard => (FirPattern::Wildcard, Vec::new()),
                MirPattern::Int(n) => (FirPattern::Int(*n), Vec::new()),
                MirPattern::Bool(v) => (FirPattern::Bool(*v), Vec::new()),
                MirPattern::Variant { name, tag, bindings } => {
                    let mut binds = Vec::new();
                    let mut locals = Vec::new();
                    for bnd in bindings {
                        let fb = self.fresh(self.ty(&bnd.ty)?, &bnd.local);
                        binds.push((bnd.field.clone(), fb.clone()));
                        locals.push((bnd.local.clone(), fb));
                    }
                    (FirPattern::Variant { name: name.clone(), tag: *tag, binds }, locals)
                }
            };
            out.push((pattern, arm.body.as_slice(), locals));
        }
        if !crate::mir::mir_match_exhaustive(&self.spec.mir, scrut, arms) {
            out.push((FirPattern::Wildcard, &[], Vec::new()));
        }
        Ok(out)
    }

    // @sace-calls fir_rebind
    // @sace-calls internal
    // @sace-calls fir_seq
    // @sace-calls fresh
    /// An `if` (`cond`) or `match` (`scrutinee`) statement. Without an exit inside, assigned
    /// outer locals join through one multi-binding `Let`; with one, each arm continues with the
    /// rest of the function (continuation passing, `Some`). A join goes to `b` / `env` (`None`).
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    pub(super) fn fir_branches(
        &mut self,
        cond: Option<FirExpr>,
        scrutinee: Option<FirExpr>,
        arms: Vec<(FirPattern, &[MirStmt], Vec<(String, FirBind)>)>,
        rest: &[&[MirStmt]],
        b: &mut Builder,
        env: &mut Env,
        tail: &Tail<'_>,
    ) -> Result<Option<FirExpr>, FirError> {
        let exits = arms.iter().any(|(_, body, _)| fir_has_exit(body));
        let joined: Vec<String> = if exits { Vec::new() } else { fir_assigned_outer(arms.iter().map(|(_, b, _)| *b)) };
        let mut lowered = Vec::new();
        for (pattern, body, locals) in arms {
            let mut arm_env = env.clone();
            for (local, fb) in &locals {
                arm_env.insert(local.clone(), (fb.var, fb.ty.clone()));
            }
            let e = if exits {
                let mut seq: Vec<&[MirStmt]> = vec![body];
                seq.extend_from_slice(rest);
                self.fir_seq(&seq, arm_env, tail)?
            } else {
                self.fir_seq(&[body], arm_env, &Tail::Join(&joined))?
            };
            lowered.push(FirArm { pattern, body: e });
        }
        let value = match (cond, scrutinee) {
            (Some(c), _) => {
                let mut it = lowered.into_iter().map(|a| a.body);
                let (t, e) = (it.next(), it.next());
                let (Some(t), Some(e)) = (t, e) else { return Err(internal(&self.fn_name, "`if` without two arms")) };
                FirExpr::Ite { cond: Box::new(c), then_e: Box::new(t), else_e: Box::new(e) }
            }
            (None, Some(s)) => FirExpr::Match { scrutinee: Box::new(s), arms: lowered },
            (None, None) => return Err(internal(&self.fn_name, "branch without condition")),
        };
        if exits {
            return Ok(Some(value));
        }
        let (binds, joined_env) = self.fir_rebind(&joined, std::mem::take(env))?;
        *env = joined_env;
        b.push_let(binds, value);
        Ok(None)
    }

    // @sace-calls unsupported
    // @sace-calls fresh
    /// Fresh binders for `names` (typed from `env`, or from their first assignment), and `env`
    /// with `names` rebound to them.
    pub(super) fn fir_rebind(&mut self, names: &[String], mut env: Env) -> Result<(Vec<FirBind>, Env), FirError> {
        let mut binds = Vec::new();
        for n in names {
            let ty = match env.get(n) {
                Some((_, ty)) => ty.clone(),
                None => return Err(unsupported(&self.fn_name, format!("a join of local `{n}` that is not defined before the branch"))),
            };
            let fb = self.fresh(ty, n);
            env.insert(n.clone(), (fb.var, fb.ty.clone()));
            binds.push(fb);
        }
        Ok((binds, env))
    }

    // @sace-calls unsupported
    // @sace-calls fir_lower_expr
    // @sace-calls fir_rebind
    // @sace-calls fir_seq
    // @sace-calls fresh
    // @sace-calls atom
    // @sace-calls push_let
    /// A `for` loop: its fold (or bounded quantifier) joins into `b` / `env`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn fir_for(
        &mut self,
        (var, ty): (&String, &MirType),
        start: &MirExpr,
        end: &MirExpr,
        body: &[MirStmt],
        b: &mut Builder,
        env: &mut Env,
        tail: &Tail<'_>,
    ) -> Result<(), FirError> {
        let var_ty = self.ty(ty)?;
        let s = self.fir_lower_expr(start, b, env)?;
        let s = b.atom(self, s, var_ty.clone(), "$start");
        let e = self.fir_lower_expr(end, b, env)?;
        let e = b.atom(self, e, var_ty.clone(), "$end");
        // The only short-circuit range with a reserved result is a bounded predicate.
        if let [prefix @ .., MirStmt::Assign { place, .. }, MirStmt::If { then_body, else_body, .. }] = body
            && matches!(then_body.as_slice(), [MirStmt::Break]) && else_body.is_empty()
            && (place.local.starts_with("$forall") || place.local.starts_with("$exists"))
        {
            let iv = self.fresh(var_ty, var);
            let mut inner = env.clone();
            inner.insert(var.clone(), (iv.var, iv.ty.clone()));
            let names = std::slice::from_ref(&place.local);
            let pred = self.fir_seq(&[&body[..=prefix.len()]], inner, &Tail::Join(names))?;
            let (lo, hi, body) = (Box::new(s), Box::new(e), Box::new(pred));
            let value = if place.local.starts_with("$forall") {
                FirExpr::Forall { var: iv, lo, hi, body }
            } else {
                FirExpr::Exists { var: iv, lo, hi, body }
            };
            let (binds, joined_env) = self.fir_rebind(names, std::mem::take(env))?;
            *env = joined_env;
            b.push_let(binds, value);
            return Ok(());
        }
        let (clauses, body) = split_clauses(body)?;
        let exits = fir_has_exit(body);
        if exits && !matches!(tail, Tail::Ret) {
            return Err(unsupported(&self.fn_name, "nested exiting loop"));
        }
        let state_names = fir_assigned_outer(std::iter::once(body));
        let mut init = Vec::new();
        for n in &state_names {
            let (v, _) = env.get(n).ok_or_else(|| unsupported(&self.fn_name, format!("loop state `{n}` not defined before the loop")))?;
            init.push(FirExpr::Var(*v));
        }
        let (state, mut body_env) = self.fir_rebind(&state_names, env.clone())?;
        let iv = self.fresh(var_ty, var);
        body_env.insert(var.clone(), (iv.var, iv.ty.clone()));
        let mut clause_sites = Vec::new();
        let mut invariants = self.fir_clauses(&clauses, &body_env, &mut clause_sites)?;
        // A scan without annotations still needs total correctness, never a
        // per-site fold proof. Its state assertion is simply True.
        if exits && invariants.is_empty() {
            invariants.push(FirExpr::Lit(super::FirLit::Bool(true)));
        }
        let step = if exits { Tail::Step(&state_names) } else { Tail::Join(&state_names) };
        let body_e = self.fir_seq(&[body], body_env, &step)?;
        let fold = FirExpr::ForRange { var: iv, invariants, clause_sites, start: Box::new(s), end: Box::new(e), state, init, body: Box::new(body_e) };
        let (outs, joined_env) = self.fir_rebind(&state_names, std::mem::take(env))?;
        *env = joined_env;
        b.push_let(outs, fold);
        Ok(())
    }
}

/// `true` if `stmts` contain a `return`, `break` or `continue` at any depth.
pub(super) fn fir_has_exit(stmts: &[MirStmt]) -> bool {
    stmts.iter().any(|s| match s {
        MirStmt::Return(_) | MirStmt::Break | MirStmt::Continue => true,
        MirStmt::If { then_body, else_body, .. } => fir_has_exit(then_body) || fir_has_exit(else_body),
        // A return escapes the enclosing branch too; breaks remain local.
        MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => {
            fn returns(block: &[MirStmt]) -> bool {
                block.iter().any(|stmt| match stmt {
                    MirStmt::Return(_) => true,
                    MirStmt::If { then_body, else_body, .. } => returns(then_body) || returns(else_body),
                    MirStmt::Match { arms, .. } => arms.iter().any(|a| returns(&a.body)),
                    MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => returns(body),
                    _ => false,
                })
            }
            returns(body)
        }
        MirStmt::Match { arms, .. } => arms.iter().any(|a| fir_has_exit(&a.body)),
        _ => false,
    })
}

// @sace-calls expr_children
// @sace-calls stmt_parts
// @sace-calls seq_updated_local
/// Locals assigned in `blocks` (assignment, `arraySet`, `edit` argument, or in-place sequence
/// update) that are not declared inside them, in first-occurrence order.
pub(super) fn fir_assigned_outer<'b>(blocks: impl Iterator<Item = &'b [MirStmt]>) -> Vec<String> {
    let mut declared = BTreeSet::new();
    let mut assigned: Vec<String> = Vec::new();
    let mut stack: Vec<&MirStmt> = Vec::new();
    for block in blocks {
        stack.extend(block.iter().rev());
        while let Some(s) = stack.pop() {
            match s {
                MirStmt::Let { name, value, .. } => {
                    declared.insert(name.clone());
                    if name.starts_with("$view")
                        && let MirExprKind::View { op: crate::mir::ViewOp::AsSlice, args } = &value.kind
                        && let Some(MirExpr { kind: MirExprKind::Local(owner), .. }) = args.first()
                    {
                        assigned.push(owner.clone());
                    }
                }
                MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } => assigned.push(place.local.clone()),
                MirStmt::ForRange { var, .. } => {
                    declared.insert(var.clone());
                }
                MirStmt::Match { arms, .. } => {
                    for arm in arms {
                        if let MirPattern::Variant { bindings, .. } = &arm.pattern {
                            declared.extend(bindings.iter().map(|b| b.local.clone()));
                        }
                    }
                }
                _ => {}
            }
            let (mut exprs, bodies) = crate::mir::refs::stmt_parts(s);
            for body in bodies.into_iter().rev() {
                stack.extend(body.iter().rev());
            }
            while let Some(e) = exprs.pop() {
                assigned.extend(super::seq::seq_updated_local(e).map(str::to_string));
                if let MirExprKind::Call { args, .. } = &e.kind {
                    assigned.extend(args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.clone()) } else { None }));
                }
                exprs.extend(crate::mir::refs::expr_children(e));
            }
        }
    }
    let mut seen = BTreeSet::new();
    assigned.into_iter().filter(|n| !declared.contains(n) && seen.insert(n.clone())).collect()
}

// A clause comprises its expression preamble and one final named binding.
// The following runtime trap and measure bookkeeping are represented by
// the loop specification itself, never by assignments to user state.
type Clause<'a> = (&'a String, &'a [MirStmt], &'a MirStmt);

fn split_clauses(mut stmts: &[MirStmt]) -> Result<(Vec<Clause<'_>>, &[MirStmt]), FirError> {
    let mut clauses = Vec::new();
    while let Some((i, name)) = stmts.iter().enumerate().find_map(|(i, s)| match s {
        MirStmt::Let { name, .. } if name.starts_with("$spec.") || name.starts_with("$guard") => Some((i, name)),
        _ => None,
    }) {
        if name.starts_with("$guard") { break; }
        let (prefix, rest) = stmts.split_at(i + 1);
        let [trap @ MirStmt::TrapIf { code: crate::mir::TRAP_CONTRACT, .. }, rest @ ..] = rest else {
            return Err(unsupported("loop", "malformed invariant check"));
        };
        clauses.push((name, prefix, trap));
        if name.starts_with("$spec.decreases") {
            let [MirStmt::Assign { .. }, MirStmt::Assign { .. }, rest @ ..] = rest else {
                return Err(unsupported("loop", "malformed measure check"));
            };
            stmts = rest;
            break;
        }
        stmts = rest;
    }
    Ok((clauses, stmts))
}

impl FnCx<'_> {
    // @sace-calls fir_no_update
    fn fir_clauses(&mut self, clauses: &[Clause<'_>], env: &Env, sites: &mut Vec<super::SiteId>) -> Result<Vec<FirExpr>, FirError> {
        self.fir_no_update(&clauses.iter().map(|c| c.1).collect::<Vec<_>>())?;
        clauses.iter().map(|(name, prefix, trap)| {
            let key = (crate::mir::sites::site_addr(*trap), super::SiteKind::Contract, 0);
            sites.push(self.sites.lookup(key).ok_or_else(|| unsupported("loop", "missing clause site"))?);
            self.fir_seq(&[prefix], env.clone(), &Tail::Join(std::slice::from_ref(*name)))
        }).collect()
    }

    // @sace-calls push_let
    // @sace-calls fir_no_update
    /// A specified `while` loop: its state joins into `b` / `env`.
    pub(super) fn fir_while(&mut self, stmts: &[MirStmt], b: &mut Builder, env: &mut Env, tail: &Tail<'_>) -> Result<(), FirError> {
        let (clauses, guarded) = split_clauses(stmts)?;
        let Some((i, guard)) = guarded.iter().enumerate().find_map(|(i, s)| match s {
            MirStmt::Let { name, .. } if name.starts_with("$guard") => Some((i, name)),
            _ => None,
        }) else { return Err(unsupported(&self.fn_name, "`while` loops without specifications. Add `invariant` and `decreases` clauses or use a bounded `for i in 0..N` loop")) };
        let (condition, guarded) = guarded.split_at(i + 1);
        let [MirStmt::If { then_body, else_body, .. }, body @ ..] = guarded else {
            return Err(unsupported(&self.fn_name, "malformed while guard"));
        };
        let (measures, body) = split_clauses(body)?;
        if !matches!(then_body.as_slice(), [MirStmt::Break]) || !else_body.is_empty() {
            return Err(unsupported(&self.fn_name, "malformed while exit"));
        }
        let exits = fir_has_exit(body);
        if exits && !matches!(tail, Tail::Ret) {
            return Err(unsupported(&self.fn_name, "nested exiting loop"));
        }
        self.fir_no_update(&[condition])?;
        let names = fir_assigned_outer(std::iter::once(body));
        let init = names.iter().map(|n| env.get(n).map(|(v, _)| FirExpr::Var(*v))
            .ok_or_else(|| unsupported(&self.fn_name, format!("missing loop state {n}")))).collect::<Result<_, _>>()?;
        let (state, inner) = self.fir_rebind(&names, env.clone())?;
        let mut clause_sites = Vec::new();
        let invariants = self.fir_clauses(&clauses, &inner, &mut clause_sites)?;
        let decreases = self.fir_clauses(&measures, &inner, &mut clause_sites)?.pop().map(Box::new);
        let cond = self.fir_seq(&[condition], inner.clone(), &Tail::Join(std::slice::from_ref(guard)))?;
        let step = if exits { Tail::Step(&names) } else { Tail::Join(&names) };
        let body = self.fir_seq(&[body], inner, &step)?;
        let value = FirExpr::While { cond: Box::new(cond), invariants, clause_sites, decreases, body: Box::new(body), state, init };
        let (binds, joined_env) = self.fir_rebind(&names, std::mem::take(env))?;
        *env = joined_env;
        b.push_let(binds, value);
        Ok(())
    }

    // @sace-calls fir_assigned_outer
    /// Rejects a loop condition or clause (`blocks`) that updates an outer local: it is lowered
    /// against a copy of the loop state, so the update would be lost (`while listPush(xs, 1) < n`).
    fn fir_no_update(&self, blocks: &[&[MirStmt]]) -> Result<(), FirError> {
        match fir_assigned_outer(blocks.iter().copied()).first() {
            Some(x) => Err(unsupported(&self.fn_name, format!("a loop condition or clause that updates `{x}`"))),
            None => Ok(()),
        }
    }

    // @sace-calls fir_expr_updates
    // @sace-calls mir_mentions
    /// Rejects an operand (a value, or an `edit` root) that updates in place a local an earlier
    /// operand of the same call, constructor or array literal read (`listPush(xs, listPush(xs,
    /// 1))`): `FIR` would keep the earlier pre-update value where the runtime reads the updated,
    /// shared handle.
    pub(super) fn fir_fresh_operands(&self, ops: &[(Option<&MirExpr>, Option<&str>)]) -> Result<(), FirError> {
        for (i, (value, _)) in ops.iter().enumerate() {
            let mut updated = Vec::new();
            if let Some(v) = value {
                fir_expr_updates(v, &mut updated);
            }
            let read = |x: &str| ops[..i].iter().any(|(v, root)| *root == Some(x) || v.is_some_and(|v| super::seq_alias::mir_mentions(v, x)));
            if let Some(x) = updated.into_iter().find(|x| read(x)) {
                return Err(unsupported(&self.fn_name, format!("an operand that updates `{x}` in place after an earlier operand of the same call or aggregate read it")));
            }
        }
        Ok(())
    }
}

// @sace-calls expr_children
// @sace-calls seq_updated_local
/// Locals `e` updates in place at any depth (in-place sequence builtins, `edit` arguments).
fn fir_expr_updates<'e>(e: &'e MirExpr, out: &mut Vec<&'e str>) {
    out.extend(super::seq::seq_updated_local(e));
    if let MirExprKind::Call { args, .. } = &e.kind {
        out.extend(args.iter().filter_map(|a| if let MirArg::Place(p) = a { Some(p.local.as_str()) } else { None }));
    }
    crate::mir::refs::expr_children(e).into_iter().for_each(|c| fir_expr_updates(c, out));
}

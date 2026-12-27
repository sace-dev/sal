//! Lexical scopes and MVS ownership of `Own` boxes during `SAL-MIR` lowering.
//!
//! A value *needs drop* when it holds `Own` handles inline ([`MirModule::needs_drop`]) or secret
//! storage to scrub (its recorded `Secret` qualifiers, SAL 1.1.4). Every owned local (`let` / `var`, `take`
//! parameters, owned compiler temporaries, non-owning secret `match` bindings) is registered
//! with its scope depth and released by an explicit [`MirStmt::Drop`] (scrub, free, then zero)
//! when the scope falls through, on `break` / `continue` out of it, and on `return`.
//! Overwriting a place drops the old value after the new one is computed. Only `Own` holders
//! are deep-cloned or moved; secret bytes are plain copies, each scrubbed by its own `Drop`.
//!
//! Expressions are *borrowed* (places, match bindings, peeking `unbox`) or *fresh* (calls,
//! constructors, `own`, clones). A borrowed value entering an owning position (`let`,
//! assignment, `return`, constructor field, `take` argument, `own`) is deep-cloned, except a
//! `take x` / the overwritten local of `x = ...x...` / `return x`, which *move* (copy the
//! handles, then zero the source so its later drop is a no-op). A fresh value in a read
//! position is parked in an owned temporary so it is dropped with its scope.
//!
//! Owned temporaries are declared (zeroed) before the statement whose preamble fills them, so
//! their drop is in scope and harmless on paths that never assigned them.
//!
//! [`MirModule::needs_drop`]: super::MirModule::needs_drop

use super::lower::{FnLower, not};
use super::secret_scrub::SecretQual;
use super::stmt::lowered_ends;
use super::{MirError, MirExpr, MirExprKind, MirPattern, MirPlace, MirStmt, MirType, TRAP_CONTRACT, ViewOp};
use super::contracts::ensures_reads_outside_old;
use sal_core::ast::{CallArg, ContractClause, Expr, ParamMode};

fn whole(local: &str, ty: &MirType) -> MirPlace {
    MirPlace { local: local.to_string(), fields: Vec::new(), ty: ty.clone() }
}

fn read_local(local: &str, ty: &MirType) -> MirExpr {
    MirExpr::new(ty.clone(), MirExprKind::Local(local.to_string()))
}

/// `true` if `e` reads storage owned elsewhere (a place, a binding, a peeking `unbox`, a
/// slice element), so owning its value requires a deep copy or a move.
pub(super) fn is_borrowed(e: &MirExpr) -> bool {
    match &e.kind {
        MirExprKind::Local(_) | MirExprKind::Field { .. } | MirExprKind::ArrayGet { .. } => true,
        MirExprKind::Unbox { take, .. } => !take,
        MirExprKind::View { op, .. } => *op == ViewOp::SliceGet,
        _ => false,
    }
}

/// Occurrences of variable `name` in `e` (`2`, i.e. "not exactly once", for branch
/// expressions whose statements are not scanned).
pub(super) fn var_uses(e: &Expr, name: &str) -> usize {
    match e {
        Expr::Var(n, _) => usize::from(n == name),
        Expr::IntLit(..) | Expr::FloatLit(..) | Expr::BoolLit(..) | Expr::StrLit(..) => 0,
        Expr::UnitWrap { expr, .. } | Expr::Cast { expr, .. } | Expr::Unary { expr, .. } | Expr::Old { expr, .. } => var_uses(expr, name),
        Expr::FieldAccess { base, .. } => var_uses(base, name),
        Expr::Binary { lhs, rhs, .. } => var_uses(lhs, name) + var_uses(rhs, name),
        Expr::ArrayLit { elements, .. } => elements.iter().map(|x| var_uses(x, name)).sum(),
        Expr::Call { args, .. } => args.iter().map(|a| var_uses(&a.expr, name)).sum(),
        Expr::MethodCall { .. }
        | Expr::Try { .. }
        | Expr::If { .. }
        | Expr::IfLet { .. }
        | Expr::Match { .. }
        | Expr::Closure { .. }
        | Expr::Unsafe { .. }
        | Expr::CallExpr { .. } => 2,
    }
}

impl FnLower<'_, '_> {
    /// `true` if values of `ty` hold `Own` boxes (and so are dropped, cloned or moved).
    pub(super) fn owning(&self, ty: &MirType) -> bool {
        self.m.tys.needs_drop(ty)
    }

    // @sace-calls dropped
    // @sace-calls local_qual
    /// Register `local` as owned by the innermost scope (a no-op for types without a `Drop`).
    pub(super) fn own_local(&mut self, local: &str, ty: &MirType) {
        if self.dropped(ty, self.local_qual(local)) {
            self.owned.push((self.scopes.len(), local.to_string(), ty.clone()));
        }
    }

    // @sace-calls own_local
    // @sace-calls owning
    /// Register the payload bindings of `pattern` that copy secret bytes out of the scrutinee
    /// (borrowed `Own` holders stay with their owner, which drops them).
    pub(super) fn own_bindings(&mut self, pattern: &MirPattern) {
        if let MirPattern::Variant { bindings, .. } = pattern {
            for b in bindings {
                if !self.owning(&b.ty) {
                    self.own_local(&b.local, &b.ty);
                }
            }
        }
    }

    pub(super) fn is_owned(&self, local: &str) -> bool {
        self.owned.iter().any(|(_, l, _)| l == local)
    }

    /// `Drop`s, innermost first, of every owned local deeper than scope depth `base`.
    pub(super) fn drops_above(&self, base: usize) -> Vec<MirStmt> {
        let deeper = self.owned.iter().rev().filter(|(depth, ..)| *depth > base);
        deeper.map(|(_, local, ty)| MirStmt::Drop(whole(local, ty))).collect()
    }

    /// Forget the innermost scope and its owned locals without dropping them.
    pub(super) fn discard_scope(&mut self) {
        let depth = self.scopes.len();
        self.owned.retain(|(d, ..)| *d < depth);
        self.scopes.pop();
    }

    // @sace-calls drops_above
    // @sace-calls discard_scope
    // @sace-calls lowered_ends
    /// Close the innermost scope, dropping its owned locals at the end of `out` unless control
    /// already left it.
    pub(super) fn close_scope(&mut self, out: &mut Vec<MirStmt>) {
        if !lowered_ends(out) {
            out.extend(self.drops_above(self.scopes.len().saturating_sub(1)));
        }
        self.discard_scope();
    }

    // @sace-calls own_local
    // @sace-calls secret_bind
    /// Declare the owned temporary `name` (zeroed, qualified by `qual`) ahead of the current statement.
    pub(super) fn hoist_owned(&mut self, name: &str, ty: &MirType, qual: SecretQual) {
        self.secret_bind(name, qual);
        let zero = MirExpr::new(ty.clone(), MirExprKind::Zero);
        self.hoisted.push(MirStmt::Let { name: name.to_string(), ty: ty.clone(), value: zero });
        self.own_local(name, ty);
    }

    /// Hand a single-use owned temporary over to an owning position (it is no longer dropped).
    fn adopt_temp(&mut self, name: &str) -> bool {
        if !self.temps.remove(name) {
            return false;
        }
        self.owned.retain(|(_, l, _)| l != name);
        true
    }

    // @sace-calls hoist_owned
    // @sace-calls lowered_ends
    // @sace-calls whole
    // @sace-calls read_local
    // @sace-calls expr_qual
    /// Park an owning sibling (a constructor field, array element or `take` argument already
    /// made owned) in an owned `$sib` slot as soon as it is lowered, so a `try` / `return` /
    /// `break` / `continue` taken by a *later* sibling drops it. [`Self::adopt_siblings`] hands
    /// every slot to the node right before it is built.
    pub(super) fn hold_sibling(&mut self, v: MirExpr, held: &mut Vec<String>) -> MirExpr {
        if !self.owning(&v.ty) || matches!(v.kind, MirExprKind::Zero) || lowered_ends(&self.pre) {
            return v;
        }
        let name = self.fresh("$sib");
        let ty = v.ty.clone();
        self.hoist_owned(&name, &ty, self.expr_qual(&v));
        self.pre.push(MirStmt::Assign { place: whole(&name, &ty), value: v });
        held.push(name.clone());
        read_local(&name, &ty)
    }

    /// The node consuming the `held` sibling slots is built: they are no longer dropped here.
    pub(super) fn adopt_siblings(&mut self, held: &[String]) {
        self.owned.retain(|(_, l, _)| !held.contains(l));
    }

    // @sace-calls hoist_owned
    // @sace-calls is_borrowed
    // @sace-calls whole
    /// The statement binding spill temporary `name` to `value`. A *borrowed* owning value is
    /// deep-cloned into an owned temporary (dropped with the scope), so a later sibling that
    /// mutates or frees the source (`f(xs, g(edit xs))`) cannot leave the snapshot dangling.
    pub(super) fn spill_stmt(&mut self, name: &str, value: MirExpr) -> MirStmt {
        let ty = value.ty.clone();
        if self.owning(&ty) && is_borrowed(&value) {
            self.hoist_owned(name, &ty, self.expr_qual(&value));
            let clone = MirExpr::new(ty.clone(), MirExprKind::DeepClone(Box::new(value)));
            return MirStmt::Assign { place: whole(name, &ty), value: clone };
        }
        MirStmt::Let { name: name.to_string(), ty, value }
    }

    // @sace-calls hoist_owned
    // @sace-calls whole
    // @sace-calls read_local
    // @sace-calls local_qual
    /// Move owned local `name` into a fresh single-use temporary and zero the source.
    pub(super) fn move_local(&mut self, name: &str, ty: &MirType) -> MirExpr {
        let mv = self.fresh("$mv");
        self.hoist_owned(&mv, ty, self.local_qual(name).clone());
        self.temps.insert(mv.clone());
        self.pre.push(MirStmt::Assign { place: whole(&mv, ty), value: read_local(name, ty) });
        self.pre.push(MirStmt::Assign { place: whole(name, ty), value: MirExpr::new(ty.clone(), MirExprKind::Zero) });
        read_local(&mv, ty)
    }

    // @sace-calls is_borrowed
    // @sace-calls adopt_temp
    // @sace-calls is_owned
    // @sace-calls move_local
    /// `v` as an owned value for an owning position: borrowed values are deep-cloned, except
    /// single-use temporaries and the overwritten local of the current assignment (moved).
    pub(super) fn owned_value(&mut self, v: MirExpr) -> MirExpr {
        if !self.owning(&v.ty) || !is_borrowed(&v) {
            return v;
        }
        if let MirExprKind::Local(name) = &v.kind {
            let name = name.clone();
            if self.adopt_temp(&name) {
                return v;
            }
            if self.move_candidate.as_deref() == Some(name.as_str()) && self.is_owned(&name) {
                self.move_candidate = None;
                let moved = self.move_local(&name, &v.ty);
                return self.owned_value(moved);
            }
        }
        MirExpr::new(v.ty.clone(), MirExprKind::DeepClone(Box::new(v)))
    }

    // @sace-calls hoist_owned
    // @sace-calls secret_read
    // @sace-calls expr_qual
    /// `v` in a read position: a fresh owning value (or secret one, see `secret_read`) is parked
    /// in an owned temporary (dropped with the current scope); anything else is unchanged.
    pub(super) fn read_value(&mut self, v: MirExpr) -> MirExpr {
        if !self.owning(&v.ty) {
            let qual = self.expr_qual(&v);
            return self.secret_read(v, &qual);
        }
        if is_borrowed(&v) || matches!(v.kind, MirExprKind::Zero) {
            return v;
        }
        let name = self.fresh("$own");
        self.hoist_owned(&name, &v.ty, self.expr_qual(&v));
        let ty = v.ty.clone();
        self.pre.push(MirStmt::Assign { place: whole(&name, &ty), value: v });
        read_local(&name, &ty)
    }

    /// Lower a call argument; `take x` of an owned local moves it out of `x`.
    pub(super) fn arg_value(&mut self, arg: &CallArg, hint: Option<&MirType>) -> Result<MirExpr, MirError> {
        let v = self.lower_expr(&arg.expr, hint)?;
        if arg.mode == ParamMode::Take
            && let MirExprKind::Local(name) = &v.kind
            && self.owning(&v.ty)
            && self.is_owned(name)
        {
            let name = name.clone();
            return Ok(self.move_local(&name, &v.ty));
        }
        Ok(v)
    }

    /// `e` (already lowered to `v`) as the value leaving scopes deeper than `base`: a plain
    /// owned local declared there is moved (its last use), anything else is `owned_value`.
    // @sace-calls last_use_moves
    pub(super) fn last_use(&mut self, e: &Expr, v: MirExpr, base: usize) -> MirExpr {
        if self.last_use_moves(e, &v, base)
            && let MirExprKind::Local(name) = &v.kind
        {
            let name = name.clone();
            let moved = self.move_local(&name, &v.ty);
            return self.owned_value(moved);
        }
        self.owned_value(v)
    }

    /// Whether [`Self::last_use`] moves `v` (the lowering of `e`): a plain owned local declared
    /// deeper than `base`.
    fn last_use_moves(&self, e: &Expr, v: &MirExpr, base: usize) -> bool {
        matches!((e, &v.kind), (Expr::Var(..), MirExprKind::Local(name))
            if self.owning(&v.ty) && self.owned.iter().any(|(d, l, _)| l == name && *d > base))
    }

    // @sace-calls is_owned
    /// Bind `v` to an unowned temporary in `out` so it is computed before pending drops
    /// (constants and compiler temporaries are already independent of them, unless the
    /// temporary itself is dropped: a secret `$br` join is scrubbed with its scope).
    pub(super) fn park(&mut self, base: &str, v: MirExpr, out: &mut Vec<MirStmt>) -> MirExpr {
        let constant = matches!(v.kind, MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Zero);
        if constant || matches!(&v.kind, MirExprKind::Local(n) if n.starts_with('$') && !self.is_owned(n)) {
            return v;
        }
        let name = self.fresh(base);
        let ty = v.ty.clone();
        out.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value: v });
        read_local(&name, &ty)
    }

    // @sace-calls ensures_reads_outside_old
    // @sace-calls secret_bind
    // @sace-calls local_qual
    // @sace-calls own_local
    // @sace-calls fresh
    // @sace-calls read_local
    /// Deep-clone every owning `take` parameter that `ensures` reads (outside `old(...)`) into a
    /// hidden owned `$ens_param_<name>` local at entry. The body may move the parameter (zeroing
    /// it) before any `return`, so `ensures` reads the snapshot, while `return x` still moves
    /// `x` itself into `result`. The snapshot is dropped with the function scope on every
    /// return and before a failing `ensures` traps.
    pub(super) fn snapshot_ensures_params(&mut self, out: &mut Vec<MirStmt>) {
        let decl = self.decl;
        for p in &decl.sig.params {
            if p.mode != ParamMode::Take || !ensures_reads_outside_old(&decl.contracts, &p.name) {
                continue;
            }
            let Some((local, ty)) = self.params.get(&p.name).cloned() else { continue };
            if !self.owning(&ty) {
                continue;
            }
            let name = self.fresh(&format!("$ens_param_{}", p.name));
            let value = MirExpr::new(ty.clone(), MirExprKind::DeepClone(Box::new(read_local(&local, &ty))));
            out.push(MirStmt::Let { name: name.clone(), ty: ty.clone(), value });
            self.secret_bind(&name, self.local_qual(&local).clone());
            self.own_local(&name, &ty);
            self.ens_params.insert(p.name.clone(), (name, ty));
        }
    }

    // @sace-calls drops_above
    // @sace-calls dropped
    // @sace-calls whole
    // @sace-calls not
    /// The check of one lowered `ensures` condition. On failure every owned local (and an
    /// owning or secret `result`) is dropped before the contract trap, so a failed contract
    /// leaks nothing and leaves no unscrubbed `Secret<T>` result behind.
    fn ensures_check(&self, cond: MirExpr, result: Option<&str>) -> MirStmt {
        let mut drops = self.drops_above(0);
        if let Some(name) = result.filter(|_| self.dropped(&self.ret, &self.secrets.ret)) {
            drops.push(MirStmt::Drop(whole(name, &self.ret)));
        }
        if drops.is_empty() {
            return MirStmt::TrapIf { cond: not(cond), code: TRAP_CONTRACT };
        }
        drops.push(MirStmt::TrapIf { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(true)), code: TRAP_CONTRACT });
        MirStmt::If { cond: not(cond), then_body: drops, else_body: Vec::new() }
    }

    // @sace-calls flush
    // @sace-calls lowered_ends
    // @sace-calls last_use
    // @sace-calls park
    // @sace-calls drops_above
    // @sace-calls last_use_moves
    // @sace-calls ensures_check
    // @sace-calls secret_bind
    // @sace-calls secret_join
    // @sace-calls secret_box_value
    // @sace-calls secret_ret
    /// `return [value]`: the value (moved when it is a local), every owned local dropped, then
    /// the `ensures` checks over `result`.
    pub(super) fn lower_return(&mut self, value: Option<&Expr>, out: &mut Vec<MirStmt>) -> Result<(), MirError> {
        let ret = self.ret.clone();
        let mark = self.owned.len();
        // `(source name, MIR local)` of a moved `return x`: a shadowing local is not the param.
        let mut moved_param = None;
        let val = match value {
            Some(e) => {
                let qual = self.secrets.ret.clone();
                let v = self.typed(e, &ret, "return")?;
                self.secret_join(&v, &qual);
                let v = self.secret_box_value(v, &qual);
                if let (Expr::Var(name, _), MirExprKind::Local(local)) = (e, &v.kind)
                    && self.last_use_moves(e, &v, 0)
                {
                    moved_param = Some((name.clone(), local.clone()));
                }
                Some(self.last_use(e, v, 0))
            }
            None => None,
        };
        self.flush(out);
        if lowered_ends(out) {
            self.owned.truncate(mark.min(self.owned.len()));
            return Ok(());
        }
        if !self.decl.contracts.iter().any(|c| matches!(c, ContractClause::Ensures(..))) {
            let drops = self.drops_above(0);
            let val = match val {
                Some(v) if !drops.is_empty() => Some(self.park("$ret", v, out)),
                other => other,
            };
            val.iter().for_each(|v| self.secret_ret(v));
            out.extend(drops);
            out.push(MirStmt::Return(val));
            self.owned.truncate(mark.min(self.owned.len()));
            return Ok(());
        }
        let result = val.or_else(|| (!ret.is_aggregate()).then(|| MirExpr::new(ret.clone(), MirExprKind::Zero)));
        let binding = result.map(|value| {
            let name = self.fresh("result");
            self.secret_bind(&name, self.secrets.ret.clone());
            out.push(MirStmt::Let { name: name.clone(), ty: ret.clone(), value });
            name
        });
        let mut scope = self.params.clone();
        // Snapshotted `take` parameters (possibly moved and zeroed by now) read their snapshot.
        scope.extend(self.ens_params.clone());
        if let Some(name) = &binding {
            scope.insert("result".to_string(), (name.clone(), ret.clone()));
            // `return x` moved the `take` parameter `x` itself (not a local shadowing it):
            // `ensures` reads it through `result`.
            if let Some((param, local)) = moved_param
                && !self.ens_params.contains_key(&param)
                && self.params.get(&param).is_some_and(|(param_local, _)| *param_local == local)
            {
                scope.insert(param, (name.clone(), ret.clone()));
            }
        }
        let saved = std::mem::replace(&mut self.scopes, vec![scope]);
        let decl = self.decl;
        let mut res = Ok(());
        for clause in &decl.contracts {
            if let ContractClause::Ensures(e, _) = clause {
                match self.lower_expr(e, Some(&MirType::Bool)) {
                    Ok(cond) => {
                        self.flush(out);
                        out.push(self.ensures_check(cond, binding.as_deref()));
                    }
                    Err(err) => res = Err(err),
                }
            }
        }
        self.scopes = saved;
        res?;
        out.extend(self.drops_above(0));
        self.owned.truncate(mark.min(self.owned.len()));
        out.push(MirStmt::Return(binding.map(|n| MirExpr::new(ret, MirExprKind::Local(n)))));
        Ok(())
    }
}

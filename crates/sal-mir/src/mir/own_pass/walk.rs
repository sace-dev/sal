//! Flow-sensitive walk of one function for [`super::apply_direct_ownership`] (rules R1-R9).
//! States: `None` is an unreachable point; a missing local reads as `MaybeNull` (fail closed).

mod flow;

use super::links::{Links, handle_locals};
use flow::LoopFrame;
use super::{Op, OwnPassStats, SPLITTING_MUTATIONS, classify, cow_twin, direct_twin, tracked, word_slots};
use crate::mir::own_state::{
    DropAction, MutAction, OwnState, after_mutation, entry_state, join_branch, on_borrow_slice, on_copy, on_end_borrow,
    on_move, plan_drop, plan_mutation,
};
use crate::mir::{MirArg, MirError, MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use sal_core::ast::ParamMode;
use std::collections::BTreeMap;

type Env = BTreeMap<String, OwnState>;

/// A live `let view = asSlice(owner)` borrow, ended with its declaring block (R4).
struct Borrow {
    owner: String,
    saved: OwnState,
    aliased: bool,
    depth: usize,
}

struct Walk<'m> {
    module: &'m MirModule,
    scope: String,
    links: Links,
    /// `false` while a loop head is still iterating: analyze without rewriting.
    rewrite: bool,
    stats: OwnPassStats,
    borrows: Vec<Borrow>,
    loops: Vec<LoopFrame>,
    depth: usize,
}

// @sace-calls tracked
// @sace-calls entry_state
// @sace-calls collect
// @sace-calls block
/// Analyze and rewrite `func` (parameters enter with [`entry_state`]).
pub(super) fn run_function(module: &MirModule, func: &mut MirFunction) -> Result<OwnPassStats, MirError> {
    let env: Env = func.params.iter().filter(|p| tracked(&p.ty)).map(|p| (p.name.clone(), entry_state(p.mode))).collect();
    let links = Links::collect(func);
    let mut walk = Walk { module, scope: func.name.clone(), links, rewrite: true, stats: OwnPassStats::default(), borrows: Vec::new(), loops: Vec::new(), depth: 0 };
    walk.block(&mut func.body, Some(env))?;
    Ok(walk.stats)
}

// @sace-calls join_branch
/// Least upper bound of two flow states (a local missing on one side is `Uninit` there).
fn join_flow(a: Option<Env>, b: Option<Env>) -> Option<Env> {
    match (a, b) {
        (None, x) | (x, None) => x,
        (Some(mut a), Some(b)) => {
            for (name, st) in &mut a {
                *st = join_branch(*st, b.get(name).copied().unwrap_or(OwnState::Uninit));
            }
            for (name, st) in b {
                a.entry(name).or_insert(join_branch(OwnState::Uninit, st));
            }
            Some(a)
        }
    }
}

fn state(env: &Env, name: &str) -> OwnState {
    env.get(name).copied().unwrap_or(OwnState::MaybeNull)
}

impl Walk<'_> {
    // @sace-calls join_branch
    // @sace-calls members
    /// A may-copy event on `name`: its whole alias group joins `Shared`; their borrows become aliased.
    fn degrade(&mut self, env: &mut Env, name: &str) {
        for member in self.links.members(name) {
            if let Some(st) = env.get_mut(&member) {
                *st = join_branch(*st, OwnState::Shared);
            }
            for borrow in self.borrows.iter_mut().filter(|b| b.owner == member) {
                borrow.aliased = true;
            }
        }
    }

    // @sace-calls on_end_borrow
    // @sace-calls join_branch
    /// `env` with every borrow opened deeper than `depth` ended (a jump out of its block). An
    /// owner reassigned under the borrow (`xs = ys`) is no longer `Borrowed`: its saved state
    /// only joins what it holds now, so `Exclusive` is never restored over an alias.
    fn close_borrows(&self, mut env: Env, depth: usize) -> Env {
        for b in self.borrows.iter().rev().filter(|b| b.depth > depth) {
            if let Some(cur) = env.get_mut(&b.owner) {
                let end = on_end_borrow(b.saved, b.aliased);
                *cur = if *cur == OwnState::Borrowed { end } else { join_branch(*cur, end) };
            }
        }
        env
    }

    // @sace-calls state
    // @sace-calls on_borrow_slice
    /// R4: a `Slice` view of `owner` (bound, nested or a temporary) borrows it until the end of
    /// the current block.
    fn borrow(&mut self, env: &mut Env, owner: &str) {
        let saved = state(env, owner);
        if let Ok(borrowed) = on_borrow_slice(saved) {
            env.insert(owner.to_string(), borrowed);
            self.borrows.push(Borrow { owner: owner.to_string(), saved, aliased: false, depth: self.depth });
        }
    }

    // @sace-calls stmt
    // @sace-calls close_borrows
    /// A lexical block: borrows it opens end at its end. Dead statements are left untouched.
    fn block(&mut self, stmts: &mut [MirStmt], mut flow: Option<Env>) -> Result<Option<Env>, MirError> {
        self.depth += 1;
        for stmt in stmts {
            let Some(env) = flow else { break };
            flow = self.stmt(stmt, env)?;
        }
        self.depth -= 1;
        let flow = flow.map(|env| self.close_borrows(env, self.depth));
        self.borrows.retain(|b| b.depth <= self.depth);
        Ok(flow)
    }

    // @sace-calls tracked
    // @sace-calls join_flow
    // @sace-calls bind
    // @sace-calls expr
    // @sace-calls degrade
    // @sace-calls block
    // @sace-calls while_loop
    // @sace-calls for_loop
    // @sace-calls jump
    // @sace-calls match_arms
    // @sace-calls dropped
    fn stmt(&mut self, stmt: &mut MirStmt, mut env: Env) -> Result<Option<Env>, MirError> {
        match stmt {
            MirStmt::Let { name, ty, value } => self.bind(&mut env, name, ty, value)?,
            MirStmt::Assign { place, value } if place.fields.is_empty() => self.bind(&mut env, &place.local, &place.ty, value)?,
            MirStmt::Assign { place, value } => {
                self.expr(&mut env, value)?;
                self.degrade(&mut env, &place.local);
            }
            MirStmt::If { cond, then_body, else_body } => {
                self.expr(&mut env, cond)?;
                let then_flow = self.block(then_body, Some(env.clone()))?;
                return Ok(join_flow(then_flow, self.block(else_body, Some(env))?));
            }
            MirStmt::While { cond, body } => return self.while_loop(env, cond, body),
            MirStmt::ForRange { start, end, body, .. } => {
                self.expr(&mut env, start)?;
                self.expr(&mut env, end)?;
                return self.for_loop(env, body);
            }
            MirStmt::Break => return Ok(self.jump(env, true)),
            MirStmt::Continue => return Ok(self.jump(env, false)),
            MirStmt::ArraySet { index, value, .. } => {
                self.expr(&mut env, index)?;
                self.expr(&mut env, value)?;
            }
            MirStmt::Match { scrutinee, arms } => return self.match_arms(env, scrutinee, arms),
            MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) => {
                self.expr(&mut env, e)?;
            }
            MirStmt::Return(value) => {
                if let Some(v) = value {
                    self.expr(&mut env, v)?;
                }
                return Ok(None);
            }
            MirStmt::Drop(place) => {
                if tracked(&place.ty) {
                    self.dropped(&mut env, &place.local);
                }
            }
        }
        Ok(Some(env))
    }

    // @sace-calls join_branch
    // @sace-calls degrade
    /// After a drop the slot keeps a freed handle: a later copy-on-write op on it is a no-op.
    fn dropped(&mut self, env: &mut Env, name: &str) {
        if let Some(st) = env.get_mut(name) {
            *st = join_branch(*st, OwnState::MaybeNull);
        }
        self.degrade(env, name);
    }

    // @sace-calls tracked
    // @sace-calls state
    // @sace-calls on_copy
    // @sace-calls expr
    // @sace-calls degrade
    /// `name = value` (R1 alloc, R2 copy; a `Slice` view borrows in [`Self::expr`]; a value of
    /// unknown origin binds `MaybeNull`).
    fn bind(&mut self, env: &mut Env, name: &str, ty: &MirType, value: &mut MirExpr) -> Result<(), MirError> {
        let dest = match &value.kind {
            MirExprKind::Local(src) if tracked(&value.ty) => {
                let (src_after, copy) = on_copy(state(env, src));
                let src = src.clone();
                env.insert(src.clone(), src_after);
                self.degrade(env, &src);
                copy
            }
            _ => self.expr(env, value)?,
        };
        if tracked(ty) {
            env.insert(name.to_string(), dest);
        }
        Ok(())
    }

    // @sace-calls runtime
    // @sace-calls call
    // @sace-calls degrade
    // @sace-calls borrow
    // @sace-calls tracked
    /// Visit `e` in evaluation order; returns the state its value would bind with.
    fn expr(&mut self, env: &mut Env, e: &mut MirExpr) -> Result<OwnState, MirError> {
        match &mut e.kind {
            MirExprKind::Local(name) => {
                let name = name.clone();
                self.degrade(env, &name);
            }
            MirExprKind::Runtime { symbol, args, .. } => return self.runtime(env, symbol, args),
            MirExprKind::Call { callee, args } => self.call(env, callee, args)?,
            // Every container a view reads (`subSlice(asSlice(xs), ..)`, `f(asSlice(xs))`) is
            // borrowed; a `Slice` local operand is a view whose owner is already borrowed.
            MirExprKind::View { args, .. } => {
                for arg in args.iter_mut() {
                    match &arg.kind {
                        MirExprKind::Local(owner) if tracked(&arg.ty) => {
                            let owner = owner.clone();
                            self.borrow(env, &owner);
                        }
                        MirExprKind::Local(_) => {}
                        _ => {
                            self.expr(env, arg)?;
                        }
                    }
                }
            }
            MirExprKind::Field { base: x, .. } | MirExprKind::Unary { operand: x, .. } | MirExprKind::Cast(x) | MirExprKind::BitCount(_, x)
            | MirExprKind::OwnNew(x) | MirExprKind::DeepClone(x) | MirExprKind::Unbox { boxed: x, .. } => {
                self.expr(env, x)?;
            }
            MirExprKind::Binary { lhs, rhs, .. } | MirExprKind::Wrapping { lhs, rhs, .. } | MirExprKind::Rotate { value: lhs, count: rhs, .. }
            | MirExprKind::ArrayGet { array: lhs, index: rhs } => {
                self.expr(env, lhs)?;
                self.expr(env, rhs)?;
            }
            MirExprKind::ArrayLit(items) => {
                for item in items {
                    self.expr(env, item)?;
                }
            }
            MirExprKind::Record { fields, .. } | MirExprKind::Variant { fields, .. } => {
                for (_, field) in fields {
                    self.expr(env, field)?;
                }
            }
            MirExprKind::Int(_) | MirExprKind::Float(_) | MirExprKind::Bool(_) | MirExprKind::Str(_) | MirExprKind::DecLit(_) | MirExprKind::Zero => {}
        }
        Ok(OwnState::MaybeNull)
    }

    // @sace-calls callee_modes
    // @sace-calls tracked
    // @sace-calls state
    // @sace-calls on_move
    // @sace-calls expr
    // @sace-calls degrade
    /// R5: a `take` of a local moves it (`on_move`); every other handle argument may be stored or
    /// copied by the callee (`read` containers are mutable at runtime), so its group degrades.
    fn call(&mut self, env: &mut Env, callee: &str, args: &mut [MirArg]) -> Result<(), MirError> {
        let modes = callee_modes(self.module, callee);
        for (i, arg) in args.iter_mut().enumerate() {
            match arg {
                MirArg::Value(MirExpr { ty, kind: MirExprKind::Local(name) }) if tracked(ty) && modes.get(i) == Some(&ParamMode::Take) => {
                    let (name, before) = (name.clone(), state(env, name));
                    self.degrade(env, &name);
                    if on_move(before).is_ok() {
                        env.insert(name, OwnState::Moved);
                    }
                }
                MirArg::Value(value) => {
                    self.expr(env, value)?;
                }
                MirArg::Place(place) => self.degrade(env, &place.local),
            }
        }
        Ok(())
    }

    // @sace-calls tracked
    // @sace-calls state
    // @sace-calls on_copy
    // @sace-calls classify
    // @sace-calls expr
    // @sace-calls handle_locals
    // @sace-calls degrade
    // @sace-calls lower_op
    /// A runtime call: arguments first, then every handle a non-receiver argument may carry is
    /// degraded (it may be stored or copied, R9), then the receiver's transfer function. A
    /// receiver that is not a tracked local (`listClone(listGet(outer, 0))`) is degraded too,
    /// unless the op only reads or mutates it in place. The result binds `Exclusive` for a fresh
    /// handle, the copy state for a clone of a tracked local, and `MaybeNull` otherwise.
    fn runtime(&mut self, env: &mut Env, symbol: &mut String, args: &mut [MirExpr]) -> Result<OwnState, MirError> {
        let op = classify(symbol);
        let recv = match args.first() {
            Some(MirExpr { ty, kind: MirExprKind::Local(name) }) if op.is_some() && tracked(ty) => Some((name.clone(), ty.clone())),
            _ => None,
        };
        for arg in args.iter_mut().skip(usize::from(recv.is_some())) {
            self.expr(env, arg)?;
        }
        let keep_receiver = recv.is_some() || matches!(op, Some(Op::Fresh | Op::Read | Op::Mutate));
        let mut held = Vec::new();
        for arg in args.iter().skip(usize::from(keep_receiver)) {
            handle_locals(arg, &mut held);
        }
        for name in held {
            self.degrade(env, &name);
        }
        let (Some(op), Some((name, ty))) = (op, recv) else {
            return Ok(if op == Some(Op::Fresh) { OwnState::Exclusive } else { OwnState::MaybeNull });
        };
        match op {
            Op::Fresh | Op::Read => {}
            Op::Copy => {
                let (src_after, copy) = on_copy(state(env, &name));
                env.insert(name.clone(), src_after);
                self.degrade(env, &name);
                return Ok(copy);
            }
            Op::Mutate | Op::Drop => self.lower_op(env, symbol, &name, &ty, op == Op::Drop)?,
            Op::Other => self.degrade(env, &name),
        }
        Ok(OwnState::MaybeNull)
    }

    // @sace-calls state
    // @sace-calls plan_drop
    // @sace-calls plan_mutation
    // @sace-calls after_mutation
    // @sace-calls SPLITTING_MUTATIONS
    // @sace-calls cow_twin
    // @sace-calls direct_twin
    // @sace-calls word_slots
    // @sace-calls alone
    // @sace-calls dropped
    /// R7 / R8: pick the direct or copy-on-write symbol for a mutation / drop of `name`. Only a
    /// mutation in [`SPLITTING_MUTATIONS`] can promote a live `Shared` handle to `Exclusive`.
    fn lower_op(&mut self, env: &mut Env, symbol: &mut String, name: &str, ty: &MirType, is_drop: bool) -> Result<(), MirError> {
        let (st, cow) = (state(env, name), cow_twin(symbol).map_or_else(|| symbol.clone(), str::to_string));
        let splits = SPLITTING_MUTATIONS.contains(&cow.as_str());
        let action = plan_mutation(st);
        if !is_drop && self.rewrite && action == MutAction::TrapUseAfterMove {
            let message = format!("`{cow}` on `{name}` after it was moved out on every path");
            return Err(MirError::Verify { scope: self.scope.clone(), message });
        }
        let exclusive = if is_drop {
            plan_drop(st) == DropAction::DirectFree && self.links.alone(name)
        } else {
            action == MutAction::InPlaceReuse
        };
        let direct = exclusive && word_slots(self.module, ty);
        if self.rewrite {
            *symbol = if direct { direct_twin(&cow).map_or(cow, str::to_string) } else { cow };
            let count = match (direct, is_drop) {
                (true, false) => &mut self.stats.in_place,
                (true, true) => &mut self.stats.direct_frees,
                (false, _) => &mut self.stats.kept_cow,
            };
            *count += 1;
        }
        if is_drop {
            self.dropped(env, name);
        } else {
            env.insert(name.to_string(), after_mutation(st, splits));
        }
        Ok(())
    }
}

/// Parameter modes of a function or `extern` (empty when unknown: nothing is a `take`).
fn callee_modes(module: &MirModule, callee: &str) -> Vec<ParamMode> {
    let params = module.functions.iter().find(|f| f.name == callee).map(|f| &f.params);
    let params = params.or_else(|| module.externs.iter().find(|x| x.name == callee).map(|x| &x.params));
    params.map(|ps| ps.iter().map(|p| p.mode).collect()).unwrap_or_default()
}

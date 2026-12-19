//! The Tier 0 expression walk: one abstract evaluation per expression, branches joined, and
//! `for` loops unrolled, iterated to a fixpoint, or havocked.

use super::{Env, TIER0_UNROLL, Tier0};
use crate::tier0_iv::{Abs, Iv, tier0_prim};
use sal_core::numeric::wide::WideInt;
use sal_mir::fir::{FirBind, FirExpr, FirLit, FirPattern, FirPrim, FirType};

/// Fixpoint iterations tried before a loop's state is havocked.
const TIER0_FIX_ROUNDS: u32 = 4;

impl<'a> Tier0<'a> {
    // @sace-calls coerce
    // @sace-calls top_of
    /// Binds `binds` to `value` (one binder, none, or a destructured tuple).
    fn bind(env: &mut Env<'a>, binds: &'a [FirBind], value: Abs, def: &'a FirExpr) {
        match binds {
            [] => {}
            [b] => {
                env.vals.insert(b.var, value.coerce(&b.ty));
                if b.ty == FirType::Bool {
                    env.defs.insert(b.var, def);
                }
            }
            many => {
                let parts = match value {
                    Abs::Tuple(vs) if vs.len() == many.len() => vs,
                    _ => many.iter().map(|b| Abs::top_of(&b.ty)).collect(),
                };
                for (b, v) in many.iter().zip(parts) {
                    env.vals.insert(b.var, v.coerce(&b.ty));
                }
            }
        }
    }

    // @sace-calls bind
    // @sace-calls record
    // @sace-calls refine
    // @sace-calls is_true
    // @sace-calls walk_node
    /// Abstract value of `e`, recording every check it passes through. A straight-line chain of
    /// `let` / `check` / `ret` links (one per sequential statement) is followed in a loop, so
    /// thousands of statements never grow the Rust stack; one unit of fuel per link, as before.
    pub(super) fn walk(&mut self, e: &'a FirExpr, env: &mut Env<'a>) -> Abs {
        let mut e = e;
        loop {
            if self.fuel == 0 {
                return Abs::Top;
            }
            self.fuel -= 1;
            e = match e {
                FirExpr::Let { binds, value, body } => {
                    let v = self.walk(value, env);
                    Self::bind(env, binds, v, value);
                    body
                }
                FirExpr::Check { site, cond, then, .. } => {
                    let ok = self.walk(cond, env).is_true();
                    self.record(*site, ok);
                    Self::refine(env, cond, true);
                    then
                }
                FirExpr::Ret(x) => x,
                _ => return self.walk_node(e, env),
            };
        }
    }

    // @sace-calls walk_all
    // @sace-calls get
    // @sace-calls exact
    // @sace-calls int
    // @sace-calls join
    // @sace-calls top_of
    // @sace-calls walk_prim
    // @sace-calls walk_loop
    // @sace-calls refine
    // @sace-calls walk_requires
/// [`Self::walk`] of any other node (its fuel is already spent).
    fn walk_node(&mut self, e: &'a FirExpr, env: &mut Env<'a>) -> Abs {
        match e {
            FirExpr::Lit(FirLit::Int(v, _)) => Abs::int(Iv::exact(*v)),
            FirExpr::Lit(FirLit::Bool(b)) => Abs::Bool(Some(*b)),
            FirExpr::Var(v) => env.get(*v),
            FirExpr::Default(FirType::Int(_)) => Abs::int(Iv::exact(0)),
            FirExpr::Default(FirType::Bool) => Abs::Bool(Some(false)),
            FirExpr::Lit(FirLit::Unit | FirLit::Dec(..)) | FirExpr::Default(_) => Abs::Top,
            FirExpr::Let { .. } | FirExpr::Check { .. } | FirExpr::Ret(_) => self.walk(e, env),
            FirExpr::Ite { cond, then_e, else_e } => {
                let c = self.walk(cond, env);
                let (mut t_env, mut e_env) = (env.clone(), env.clone());
                Self::refine(&mut t_env, cond, true);
                Self::refine(&mut e_env, cond, false);
                let t = self.walk(then_e, &mut t_env);
                let f = self.walk(else_e, &mut e_env);
                // Both branches are walked (their sites recorded); a decided condition picks the value.
                match c {
                    Abs::Bool(Some(true)) => t,
                    Abs::Bool(Some(false)) => f,
                    _ => t.join(&f),
                }
            }
            FirExpr::Match { scrutinee, arms } => {
                self.walk(scrutinee, env);
                let mut out: Option<Abs> = None;
                for arm in arms {
                    let mut a_env = env.clone();
                    if let FirPattern::Variant { binds, .. } = &arm.pattern {
                        for (_, b) in binds {
                            a_env.vals.insert(b.var, Abs::top_of(&b.ty));
                        }
                    }
                    let v = self.walk(&arm.body, &mut a_env);
                    out = Some(out.map_or_else(|| v.clone(), |o| o.join(&v)));
                }
                out.unwrap_or(Abs::Top)
            }
            FirExpr::Call { callee, args } => {
                self.walk_all(args, env);
                self.fir.function(callee).map_or(Abs::Top, |f| Abs::top_of(&f.ret))
            }
            FirExpr::Requires { callee, clause, args } => self.walk_requires(callee, *clause, args, env),
            FirExpr::Ctor { fields, .. } => {
                for (_, f) in fields {
                    self.walk(f, env);
                }
                Abs::Top
            }
            FirExpr::Field { base, .. } => {
                self.walk(base, env);
                Abs::Top
            }
            FirExpr::With { base, value, .. } => {
                self.walk(base, env);
                self.walk(value, env);
                Abs::Top
            }
            FirExpr::Tuple(es) => Abs::Tuple(es.iter().map(|x| self.walk(x, env)).collect()),
            FirExpr::Array(es) => {
                self.walk_all(es, env);
                Abs::Top
            }
            FirExpr::Prim { op, args } => self.walk_prim(*op, args, env),
            // An unsupported spec invalidates even provisional site proofs for this owner.
            FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } => {
                self.fuel = 0;
                Abs::Top
            }
            FirExpr::ForRange { invariants, .. } if !invariants.is_empty() => {
                self.fuel = 0;
                Abs::Top
            }
            FirExpr::ForRange { var, start, end, state, init, body, .. } => self.walk_loop(var, start, end, state, init, body, env),
        }
    }

    fn walk_all(&mut self, es: &'a [FirExpr], env: &mut Env<'a>) {
        for x in es {
            self.walk(x, env);
        }
    }

    // @sace-calls var_of
    // @sace-calls tier0_prim
    /// A primitive: the slice predicates need the identity of their slice operand.
    fn walk_prim(&mut self, op: FirPrim, args: &'a [FirExpr], env: &mut Env<'a>) -> Abs {
        let vals: Vec<Abs> = args.iter().map(|x| self.walk(x, env)).collect();
        match (op, args, vals.as_slice()) {
            (FirPrim::SliceSet, _, [s, _, _]) => s.clone(),
            (FirPrim::SliceLen, [s], _) => {
                let len_of = Self::var_of(env, s);
                Abs::Int { iv: Iv { lo: WideInt::ZERO, hi: WideInt::from(i64::MAX) }, len_of, below_len: None }
            }
            (FirPrim::SliceIndexOk, [s, _], [_, Abs::Int { iv, below_len, .. }]) => {
                let s = Self::var_of(env, s);
                Abs::Bool((iv.lo >= 0 && s.is_some() && *below_len == s).then_some(true))
            }
            _ => tier0_prim(op, &vals),
        }
    }

    // @sace-calls walk
    // @sace-calls coerce
    // @sace-calls top_of
    /// One pass of a loop body from state `st` with the loop variable `iv`.
    fn loop_pass(&mut self, var: &'a FirBind, iv: Abs, state: &'a [FirBind], st: &Abs, body: &'a FirExpr, env: &Env<'a>) -> Abs {
        let mut env = env.clone();
        env.vals.insert(var.var, iv);
        let parts = match (st, state.len()) {
            (Abs::Tuple(vs), n) if n > 1 && vs.len() == n => vs.clone(),
            (one, 1) => vec![one.clone()],
            _ => state.iter().map(|b| Abs::top_of(&b.ty)).collect(),
        };
        for (b, v) in state.iter().zip(parts) {
            env.vals.insert(b.var, v.coerce(&b.ty));
        }
        self.walk(body, &mut env)
    }

    // @sace-calls walk
    // @sace-calls iv
    // @sace-calls join
    // @sace-calls le
    // @sace-calls of_width
    // @sace-calls top_of
    // @sace-calls loop_pass
    /// `for var in start..end` over `state`: the loop invariant (exact unrolling for small
    /// constant trip counts, a fixpoint, or havoc), then one recording pass under it.
    #[allow(clippy::too_many_arguments)]
    fn walk_loop(&mut self, var: &'a FirBind, start: &'a FirExpr, end: &'a FirExpr, state: &'a [FirBind], init: &'a [FirExpr], body: &'a FirExpr, env: &mut Env<'a>) -> Abs {
        let s = self.walk(start, env).iv();
        let e_abs = self.walk(end, env);
        let inits: Vec<Abs> = init.iter().map(|x| self.walk(x, env)).collect();
        let FirType::Int(w) = var.ty else { return Abs::top_of(&FirType::Tuple(state.iter().map(|b| b.ty.clone()).collect())) };
        let (s, e) = (s.unwrap_or(Iv::of_width(w)), e_abs.iv().unwrap_or(Iv::of_width(w)));
        let len_bound = if let Abs::Int { len_of, .. } = &e_abs { *len_of } else { None };
        let var_iv = Iv { lo: s.lo, hi: e.hi.saturating_sub(WideInt::ONE).max(s.lo) };
        let var_abs = Abs::Int { iv: var_iv, len_of: None, below_len: len_bound };
        let init_abs = if inits.len() == 1 { inits[0].clone() } else { Abs::Tuple(inits) };
        let saved = self.recording;
        self.recording = false;
        let trips = e.hi.saturating_sub(s.lo);
        let mut inv = init_abs.clone();
        let mut fixed = false;
        if trips <= TIER0_UNROLL {
            for _ in 0..trips.max(WideInt::ZERO).as_i128() {
                let next = self.loop_pass(var, var_abs.clone(), state, &inv, body, env);
                inv = inv.join(&next);
            }
            fixed = true;
        } else {
            for _ in 0..TIER0_FIX_ROUNDS {
                let next = self.loop_pass(var, var_abs.clone(), state, &inv, body, env);
                if next.le(&inv) {
                    fixed = true;
                    break;
                }
                inv = inv.join(&next);
            }
        }
        if !fixed {
            inv = Abs::top_of(&FirType::Tuple(state.iter().map(|b| b.ty.clone()).collect()));
            if state.len() == 1 {
                inv = Abs::top_of(&state[0].ty);
            }
        }
        self.recording = saved;
        let last = self.loop_pass(var, var_abs, state, &inv, body, env);
        inv.join(&last)
    }
    // @sace-calls walk
    // @sace-calls coerce
    // @sace-calls tier0_req_rename
    /// Call-site `requires` clause `clause` of `callee` on `args`: the clause body walked over
    /// the arguments' abstract values in a fresh environment, recording no site (the callee's
    /// own checks are not the caller's). Caller slice identities are renamed to the callee's
    /// slice parameters (dropped when no parameter carries them), so no caller variable id can
    /// alias a callee one. Fails closed (`Bool(None)`) on an unknown callee or clause, past
    /// [`TIER0_REQ_DEPTH`] nested clauses, and when the walk runs out of fuel or meets an
    /// unsupported spec.
    fn walk_requires(&mut self, callee: &str, clause: u32, args: &'a [FirExpr], env: &mut Env<'a>) -> Abs {
        let vals: Vec<Abs> = args.iter().map(|x| self.walk(x, env)).collect();
        let Some(c) = self.fir.function(callee).and_then(|f| f.requires.iter().find(|c| c.index == clause)) else {
            return Abs::Bool(None);
        };
        if self.req_depth >= TIER0_REQ_DEPTH || self.fuel == 0 || c.params.len() != vals.len() {
            return Abs::Bool(None);
        }
        let mut slices: std::collections::BTreeMap<sal_mir::fir::FirVar, sal_mir::fir::FirVar> = std::collections::BTreeMap::new();
        for (b, v) in c.params.iter().zip(&vals) {
            if let (FirType::Slice(_), Abs::Slice(s)) = (&b.ty, v) {
                slices.entry(*s).or_insert(b.var);
            }
        }
        let mut sub = Env::default();
        for (b, v) in c.params.iter().zip(vals) {
            let v = match (&b.ty, v) {
                (FirType::Slice(_), Abs::Slice(s)) => Abs::Slice(slices.get(&s).copied().unwrap_or(b.var)),
                (FirType::Slice(_), _) => Abs::Slice(b.var),
                (_, v) => tier0_req_rename(v, &slices),
            };
            sub.vals.insert(b.var, v.coerce(&b.ty));
        }
        let (recording, before) = (self.recording, self.fuel);
        let budget = before.min(TIER0_REQ_FUEL);
        self.recording = false;
        self.req_depth += 1;
        self.fuel = budget;
        let holds = self.walk(&c.body, &mut sub);
        let left = self.fuel;
        self.req_depth -= 1;
        self.recording = recording;
        self.fuel = before - (budget - left);
        match holds {
            Abs::Bool(b) if left > 0 => Abs::Bool(b),
            _ => Abs::Bool(None),
        }
    }
}

/// `v` with every caller slice identity renamed through `slices` (dropped when absent).
fn tier0_req_rename(v: Abs, slices: &std::collections::BTreeMap<sal_mir::fir::FirVar, sal_mir::fir::FirVar>) -> Abs {
    let map = |s: Option<sal_mir::fir::FirVar>| s.and_then(|s| slices.get(&s).copied());
    match v {
        Abs::Int { iv, len_of, below_len } => Abs::Int { iv, len_of: map(len_of), below_len: map(below_len) },
        Abs::Slice(s) => slices.get(&s).map_or(Abs::Top, |t| Abs::Slice(*t)),
        Abs::Tuple(vs) => Abs::Tuple(vs.into_iter().map(|x| tier0_req_rename(x, slices)).collect()),
        other => other,
    }
}

/// Abstract steps one call-site `requires` evaluation may spend (charged to the owner's fuel).
const TIER0_REQ_FUEL: u64 = 20_000;

/// Nested call-site `requires` clauses evaluated before Tier 0 gives up on one (recursive and
/// mutually recursive clauses stay unknown).
const TIER0_REQ_DEPTH: u8 = 4;

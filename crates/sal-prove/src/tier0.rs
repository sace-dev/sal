//! Tier 0: a fast, in-process, solver-free prover over `FIR`.
//!
//! An abstract interpreter walks a function (or law) once with [`Abs`] values: integer
//! intervals clamped to their width, a symbolic `i < sliceLength(s)` bound, and three-valued
//! booleans. Conditions refine the intervals of the variables they compare on each branch
//! edge (short-circuit `a and b` is `Ite(a, b, false)`, so `b` is walked under `a`), a passed
//! check refines its operands (`CountOk`, `IndexOk`, `SliceIndexOk`, `CastOk`), `requires`
//! clauses are assumed, and `for` loops are unrolled up to [`TIER0_UNROLL`] trips (joining
//! states) or iterated to a fixpoint, else their state is havocked. A site is proved only when
//! its predicate holds on every visit; anything else stays unknown, so Tier 0 never
//! false-proves (it never refutes either).

use crate::tier0_iv::{Abs, Iv};
use sal_core::numeric::wide::WideInt;
use sal_mir::fir::{FirCmp, FirExpr, FirFn, FirLaw, FirLit, FirModule, FirParam, FirPrim, FirVar, SiteId};
use std::collections::{BTreeMap, BTreeSet};

/// Loops with a constant trip count up to this many iterations are unrolled exactly.
pub const TIER0_UNROLL: i128 = 64;

/// Version of the Tier 0 prover: part of every proof-cache key (bump it with any change to
/// what Tier 0 proves, so stale proofs are never reused).
pub const TIER0_VERSION: &str = "sal-tier0/3";

/// Abstract steps per owner before Tier 0 gives up (every site stays unknown).
const TIER0_FUEL: u64 = 400_000;

#[derive(Debug, Clone, Default)]
struct Env<'a> {
    vals: BTreeMap<FirVar, Abs>,
    alias: BTreeMap<FirVar, FirVar>,
    defs: BTreeMap<FirVar, &'a FirExpr>,
}

impl Env<'_> {
    fn resolve(&self, v: FirVar) -> FirVar {
        self.alias.get(&v).copied().unwrap_or(v)
    }

    // @sace-calls resolve
    fn get(&self, v: FirVar) -> Abs {
        self.vals.get(&self.resolve(v)).cloned().unwrap_or(Abs::Top)
    }
}

struct Tier0<'a> {
    fir: &'a FirModule,
    seen: BTreeSet<SiteId>,
    failed: BTreeSet<SiteId>,
    recording: bool,
    fuel: u64,
    /// Nested call-site `requires` clauses being evaluated.
    req_depth: u8,
}

// @sace-calls walk
// @sace-calls record
// @sace-calls proved
// @sace-calls refine
// @sace-calls top_of
// @sace-calls is_true
// @sace-calls tier0_alias
/// The sites of `f` Tier 0 proves.
#[must_use]
pub fn tier0_fn(fir: &FirModule, f: &FirFn) -> BTreeSet<SiteId> {
    let mut t = Tier0 { fir, seen: BTreeSet::new(), failed: BTreeSet::new(), recording: true, fuel: TIER0_FUEL, req_depth: 0 };
    let mut env = Env::default();
    for p in &f.params {
        let value = match &p.bind.ty {
            sal_mir::fir::FirType::Slice(_) => Abs::Slice(p.bind.var),
            ty => Abs::top_of(ty),
        };
        env.vals.insert(p.bind.var, value);
    }
    let params: Vec<FirVar> = f.params.iter().map(|p| p.bind.var).collect();
    for c in &f.requires {
        tier0_alias(&mut env, c.params.iter().map(|b| b.var), &params);
        t.walk(&c.body, &mut env);
        Tier0::refine(&mut env, &c.body, true);
    }
    t.walk(&f.body, &mut env.clone());
    let edits: Vec<&FirParam> = f.params.iter().filter(|p| p.edit).collect();
    for c in &f.ensures {
        let mut env = env.clone();
        let post: Vec<Option<FirVar>> = f.params.iter().map(|p| (!p.edit).then_some(p.bind.var)).collect();
        let olds = edits.iter().map(|p| Some(p.bind.var));
        for (b, target) in c.params.iter().zip(post.into_iter().chain(olds).chain(std::iter::repeat(None))) {
            match target {
                Some(t) => {
                    env.alias.insert(b.var, t);
                }
                None => {
                    env.vals.insert(b.var, Abs::top_of(&b.ty));
                }
            }
        }
        let holds = t.walk(&c.body, &mut env);
        if let Some(site) = c.site {
            t.record(site, holds.is_true());
        }
    }
    t.proved()
}

// @sace-calls walk
// @sace-calls record
// @sace-calls proved
// @sace-calls refine
// @sace-calls top_of
// @sace-calls is_true
// @sace-calls tier0_alias
/// The obligation sites of `law` Tier 0 proves.
#[must_use]
pub fn tier0_law(fir: &FirModule, law: &FirLaw) -> BTreeSet<SiteId> {
    let mut t = Tier0 { fir, seen: BTreeSet::new(), failed: BTreeSet::new(), recording: false, fuel: TIER0_FUEL, req_depth: 0 };
    let mut env = Env::default();
    for b in &law.params {
        env.vals.insert(b.var, Abs::top_of(&b.ty));
    }
    let params: Vec<FirVar> = law.params.iter().map(|b| b.var).collect();
    for c in &law.requires {
        tier0_alias(&mut env, c.params.iter().map(|b| b.var), &params);
        t.walk(&c.body, &mut env);
        Tier0::refine(&mut env, &c.body, true);
    }
    t.recording = true;
    for c in &law.ensures {
        let mut env = env.clone();
        tier0_alias(&mut env, c.params.iter().map(|b| b.var), &params);
        let holds = t.walk(&c.body, &mut env);
        if let Some(site) = c.site {
            t.record(site, holds.is_true());
        }
    }
    t.proved()
}

fn tier0_alias(env: &mut Env<'_>, from: impl Iterator<Item = FirVar>, to: &[FirVar]) {
    for (a, b) in from.zip(to) {
        env.alias.insert(a, *b);
    }
}

/// `op` with its operands swapped (`a op b` == `b swap(op) a`).
const fn tier0_swap(op: FirCmp) -> FirCmp {
    match op {
        FirCmp::Lt => FirCmp::Gt,
        FirCmp::Le => FirCmp::Ge,
        FirCmp::Gt => FirCmp::Lt,
        FirCmp::Ge => FirCmp::Le,
        other => other,
    }
}

/// The negation of `op`.
const fn tier0_negate(op: FirCmp) -> FirCmp {
    match op {
        FirCmp::Lt => FirCmp::Ge,
        FirCmp::Le => FirCmp::Gt,
        FirCmp::Gt => FirCmp::Le,
        FirCmp::Ge => FirCmp::Lt,
        FirCmp::Eq => FirCmp::Ne,
        FirCmp::Ne => FirCmp::Eq,
    }
}

// @sace-calls meet
/// The values `a` may take when `a op b` holds for some `b` in `b`.
fn tier0_narrow(op: FirCmp, a: Iv, b: Iv) -> Option<Iv> {
    match op {
        FirCmp::Lt => a.meet(Iv { lo: WideInt::MIN, hi: b.hi.checked_sub(WideInt::ONE)? }),
        FirCmp::Le => a.meet(Iv { lo: WideInt::MIN, hi: b.hi }),
        FirCmp::Gt => a.meet(Iv { lo: b.lo.checked_add(WideInt::ONE)?, hi: WideInt::MAX }),
        FirCmp::Ge => a.meet(Iv { lo: b.lo, hi: WideInt::MAX }),
        FirCmp::Eq => a.meet(b),
        FirCmp::Ne if b.lo == b.hi && a.lo == b.lo && a.lo < a.hi => Some(Iv { lo: a.lo + 1, hi: a.hi }),
        FirCmp::Ne if b.lo == b.hi && a.hi == b.lo && a.lo < a.hi => Some(Iv { lo: a.lo, hi: a.hi - 1 }),
        FirCmp::Ne => Some(a),
    }
}

impl<'a> Tier0<'a> {
    fn proved(&self) -> BTreeSet<SiteId> {
        if self.fuel == 0 {
            return BTreeSet::new();
        }
        self.seen.difference(&self.failed).copied().collect()
    }

    fn record(&mut self, site: SiteId, ok: bool) {
        if self.recording {
            self.seen.insert(site);
            if !ok {
                self.failed.insert(site);
            }
        }
    }

    /// Resolve scalar aliases and the original length identity for slice bounds.
    fn var_of(env: &Env<'_>, e: &FirExpr) -> Option<FirVar> {
        let FirExpr::Var(v) = e else { return None };
        match env.get(*v) {
            Abs::Slice(input) => Some(input),
            _ => Some(env.resolve(*v)),
        }
    }

    // @sace-calls get
    // @sace-calls exact
    /// Interval of a variable or literal operand without walking it.
    fn quiet_iv(env: &Env<'_>, e: &FirExpr) -> Option<(Iv, Option<FirVar>)> {
        match e {
            FirExpr::Lit(FirLit::Int(v, _)) => Some((Iv::exact(*v), None)),
            FirExpr::Var(v) => match env.get(*v) {
                Abs::Int { iv, len_of, .. } => Some((iv, len_of)),
                _ => None,
            },
            _ => None,
        }
    }

    // @sace-calls var_of
    // @sace-calls tier0_narrow
    /// Narrows variable `e` to the values satisfying `e op other`.
    fn narrow_var(env: &mut Env<'_>, e: &FirExpr, op: FirCmp, other: Iv, other_len: Option<FirVar>) {
        let Some(v) = Self::var_of(env, e) else { return };
        if let Some(Abs::Int { iv, len_of, below_len }) = env.vals.get(&v).cloned()
            && let Some(iv) = tier0_narrow(op, iv, other)
        {
            let below_len = if op == FirCmp::Lt && other_len.is_some() { other_len } else { below_len };
            env.vals.insert(v, Abs::Int { iv, len_of, below_len });
        }
    }

    // @sace-calls var_of
    // @sace-calls meet
    /// Sets variable `e` (if any) to `iv` met with its current interval.
    fn pin_var(env: &mut Env<'_>, e: &FirExpr, iv: Iv, below_len: Option<FirVar>) {
        let Some(v) = Self::var_of(env, e) else { return };
        if let Some(Abs::Int { iv: cur, len_of, below_len: old }) = env.vals.get(&v).cloned()
            && let Some(iv) = cur.meet(iv)
        {
            env.vals.insert(v, Abs::Int { iv, len_of, below_len: below_len.or(old) });
        }
    }

    // @sace-calls quiet_iv
    // @sace-calls resolve
    // @sace-calls tier0_negate
    // @sace-calls tier0_swap
    // @sace-calls refine_pred
    // @sace-calls narrow_var
    // @sace-calls pin_var
    /// Refines `env` with the knowledge that `cond` evaluated to `truth`.
    fn refine(env: &mut Env<'a>, cond: &'a FirExpr, truth: bool) {
        match cond {
            FirExpr::Prim { op: FirPrim::Cmp(c, Some(_)), args } if args.len() == 2 => {
                let op = if truth { *c } else { tier0_negate(*c) };
                if let (Some((a, la)), Some((b, lb))) = (Self::quiet_iv(env, &args[0]), Self::quiet_iv(env, &args[1])) {
                    Self::narrow_var(env, &args[0], op, b, lb);
                    Self::narrow_var(env, &args[1], tier0_swap(op), a, la);
                }
            }
            FirExpr::Prim { op: FirPrim::Not, args } if args.len() == 1 => Self::refine(env, &args[0], !truth),
            FirExpr::Ite { cond: c, then_e, else_e } if truth && matches!(**else_e, FirExpr::Lit(FirLit::Bool(false))) => {
                Self::refine(env, c, true);
                Self::refine(env, then_e, true);
            }
            FirExpr::Ite { cond: c, then_e, else_e } if !truth && matches!(**then_e, FirExpr::Lit(FirLit::Bool(true))) => {
                Self::refine(env, c, false);
                Self::refine(env, else_e, false);
            }
            FirExpr::Let { binds, value, body } => {
                if let [b] = binds.as_slice() {
                    env.defs.insert(b.var, value);
                }
                Self::refine(env, body, truth);
            }
            FirExpr::Ret(e) => Self::refine(env, e, truth),
            FirExpr::Var(v) => {
                let v = env.resolve(*v);
                if let Some(def) = env.defs.get(&v).copied() {
                    Self::refine(env, def, truth);
                }
                env.vals.insert(v, Abs::Bool(Some(truth)));
            }
            FirExpr::Prim { op, args } if truth => Self::refine_pred(env, *op, args),
            _ => {}
        }
    }

    // @sace-calls pin_var
    // @sace-calls var_of
    // @sace-calls of_width
    /// Refines the operands of a check predicate that held.
    fn refine_pred(env: &mut Env<'_>, op: FirPrim, args: &[FirExpr]) {
        match (op, args) {
            (FirPrim::CountOk(w), [c]) => Self::pin_var(env, c, Iv { lo: WideInt::ZERO, hi: WideInt::from(w.bit_width()) - 1 }, None),
            (FirPrim::IndexOk(n), [i]) => {
                if let Ok(n) = i128::try_from(n) {
                    Self::pin_var(env, i, Iv { lo: WideInt::ZERO, hi: WideInt::from(n) - 1 }, None);
                }
            }
            (FirPrim::SliceIndexOk, [s, i]) => {
                let s = Self::var_of(env, s);
                Self::pin_var(env, i, Iv { lo: WideInt::ZERO, hi: WideInt::from(i64::MAX) - 1 }, s);
            }
            (FirPrim::CastOk { to, .. }, [v]) => Self::pin_var(env, v, Iv::of_width(to), None),
            _ => {}
        }
    }
}

#[path = "tier0_walk.rs"]
mod tier0_walk;

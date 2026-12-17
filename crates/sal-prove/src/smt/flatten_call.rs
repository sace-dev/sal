//! Calls, `requires` checks, loops and primitives of the structural encoder.
//!
//! * A small contract-free callee is inlined (up to [`INLINE_DEPTH`] levels) with its checks
//!   assumed: a trap inside it is the callee's own obligation and cuts the caller's path.
//! * Any other callee is opaque (assume / guarantee): its result is havocked and every
//!   `ensures` clause is assumed of it under the call's path (its `requires` are explicit
//!   `Requires` checks before the call).
//! * A `for` loop havocs its state and its variable within `start <= i < end` (a sound
//!   trivial invariant); its result is havocked too.

use super::flatten::{Enc, Encoder, Goal, smt_and};
use super::{EncodeError, Leaf, LeafSort, layout};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirBind, FirClause, FirCmp, FirExpr, FirFn, FirPrim, FirType, SiteId};
use std::collections::BTreeMap;

/// Maximum nesting of inlined callees.
pub const INLINE_DEPTH: u32 = 3;

/// Maximum `FIR` node count of an inlined callee body.
const INLINE_NODES: usize = 1500;

/// Number of nodes of `e` (saturating at `limit`).
fn fir_size(e: &FirExpr, limit: usize) -> usize {
    let mut n = 0usize;
    let mut stack = vec![e];
    while let Some(x) = stack.pop() {
        n += 1;
        if n >= limit {
            return n;
        }
        match x {
            FirExpr::Let { value, body, .. } => stack.extend([&**value, &**body]),
            FirExpr::Ite { cond, then_e, else_e } => stack.extend([&**cond, &**then_e, &**else_e]),
            FirExpr::Match { scrutinee, arms } => {
                stack.push(scrutinee);
                stack.extend(arms.iter().map(|a| &a.body));
            }
            FirExpr::Call { args, .. } | FirExpr::Requires { args, .. } | FirExpr::Prim { args, .. } => stack.extend(args),
            FirExpr::Tuple(es) | FirExpr::Array(es) => stack.extend(es),
            FirExpr::Ctor { fields, .. } => stack.extend(fields.iter().map(|(_, e)| e)),
            FirExpr::Field { base, .. } => stack.push(base),
            FirExpr::With { base, value, .. } => stack.extend([&**base, &**value]),
            FirExpr::Check { cond, then, .. } => stack.extend([&**cond, &**then]),
            FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } => return limit,
            FirExpr::ForRange { start, end, init, body, invariants, .. } => {
                stack.extend(invariants);
                stack.extend([&**start, &**end, &**body]);
                stack.extend(init);
            }
            FirExpr::Ret(x) => stack.push(x),
            FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => {}
        }
    }
    n
}

/// The type a call to `f` returns (`Tuple([ret, edits..])` with `edit` parameters).
#[must_use]
pub fn call_ret_ty(f: &FirFn) -> FirType {
    let edits: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
    if edits.is_empty() {
        return f.ret.clone();
    }
    let mut all = vec![f.ret.clone()];
    all.extend(edits);
    FirType::Tuple(all)
}

/// One link of a straight-line chain: the path length before it and its own `ok` conjuncts.
pub(super) type ChainLink = (usize, Vec<String>);

impl Encoder<'_> {
    // @sace-calls expr
    // @sace-calls define
    // @sace-calls split
    /// `let binds = value` (its body follows): binds the defined leaves and pushes `value`'s `ok`.
    pub(super) fn enc_let_link(&mut self, binds: &[FirBind], value: &FirExpr) -> Result<ChainLink, EncodeError> {
        let v = self.expr(value)?;
        let mark = self.path.len();
        self.path.push(v.ok.clone());
        let leaves: Vec<Leaf> = v.leaves.into_iter().map(|l| self.define(l)).collect();
        match binds {
            [] => {}
            [b] => {
                self.env.insert(b.var, (leaves, b.ty.clone()));
            }
            many => {
                let tys: Vec<FirType> = many.iter().map(|b| b.ty.clone()).collect();
                for (b, part) in many.iter().zip(self.split(leaves, &tys)?) {
                    self.env.insert(b.var, (part, b.ty.clone()));
                }
            }
        }
        Ok((mark, vec![v.ok]))
    }

    // @sace-calls expr
    /// `check cond` (its continuation follows): records the goal at `site` and pushes the
    /// condition's `ok` and truth onto the path.
    pub(super) fn enc_check_link(&mut self, site: SiteId, cond: &FirExpr) -> Result<ChainLink, EncodeError> {
        let c = self.expr(cond)?;
        let cv = c.leaves.first().map(|l| l.term.clone()).ok_or("check without a condition")?;
        if self.goal_mode {
            let mut path = self.path.clone();
            path.push(c.ok.clone());
            self.goals.push(Goal { site, path, cond: cv.clone() });
        }
        let mark = self.path.len();
        self.path.push(c.ok.clone());
        self.path.push(cv.clone());
        Ok((mark, vec![c.ok, cv]))
    }

    // @sace-calls smt_and
    /// Closes `links` innermost-first around the chain's last value `r`: the path drops back to
    /// each link's mark and `ok` becomes `(and <link oks> <inner ok>)`, as nested encoding would.
    pub(super) fn enc_unwind(&mut self, links: Vec<ChainLink>, mut r: Enc) -> Enc {
        for (mark, mut oks) in links.into_iter().rev() {
            self.path.truncate(mark);
            oks.push(r.ok);
            r.ok = smt_and(&oks);
        }
        r
    }

    // @sace-calls expr
    /// Evaluates `body` in a fresh scope binding `binds` (callee / clause variables), with
    /// checks assumed instead of recorded as goals.
    pub(super) fn scoped(&mut self, binds: &[FirBind], vals: Vec<(Vec<Leaf>, FirType)>, body: &FirExpr) -> Result<Enc, EncodeError> {
        let saved_env = std::mem::take(&mut self.env);
        let saved_goal = std::mem::replace(&mut self.goal_mode, false);
        self.depth += 1;
        for (b, v) in binds.iter().zip(vals) {
            self.env.insert(b.var, v);
        }
        let r = self.expr(body);
        self.depth -= 1;
        self.goal_mode = saved_goal;
        self.env = saved_env;
        r
    }

    // @sace-calls scoped
    /// The truth of clause `c` over `vals` and its no-trap condition.
    pub(super) fn assume_clause(&mut self, c: &FirClause, vals: Vec<(Vec<Leaf>, FirType)>) -> Result<(String, String), EncodeError> {
        if self.depth > INLINE_DEPTH + 2 {
            return Err("contract nesting too deep".into());
        }
        let r = self.scoped(&c.params, vals, &c.body)?;
        let v = r.leaves.first().map(|l| l.term.clone()).ok_or("non-Bool clause")?;
        Ok((v, r.ok))
    }

    // @sace-calls exprs
    // @sace-calls fir_size
    // @sace-calls call_ret_ty
    // @sace-calls scoped
    // @sace-calls assume_clause
    // @sace-calls fresh_value
    // @sace-calls split
    /// A call: inlined when small and contract-free, else assume / guarantee.
    pub(super) fn enc_call(&mut self, callee: &str, args: &[FirExpr]) -> Result<Enc, EncodeError> {
        let vs = self.exprs(args)?;
        let ok_args = smt_and(&vs.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
        let fir = self.fir;
        let f = fir.function(callee).ok_or_else(|| format!("call to unknown `{callee}`"))?;
        let ret_ty = call_ret_ty(f);
        let vals: Vec<(Vec<Leaf>, FirType)> = vs.into_iter().map(|v| (v.leaves, v.ty)).collect();
        let contract_free = f.requires.is_empty() && f.ensures.is_empty();
        if contract_free && !fir.fn_has_target_overrides(callee) && self.depth < INLINE_DEPTH && fir_size(&f.body, INLINE_NODES) < INLINE_NODES {
            let binds: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
            let mark = self.path.len();
            self.path.push(ok_args.clone());
            let r = self.scoped(&binds, vals, &f.body);
            self.path.truncate(mark);
            let r = r?;
            return Ok(Enc { leaves: r.leaves, ty: ret_ty, ok: smt_and(&[ok_args, r.ok]) });
        }
        self.abstracted = true;
        let res = self.fresh_value("r", &ret_ty)?;
        if !f.ensures.is_empty() {
            let edit_tys: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
            let mut tys = vec![f.ret.clone()];
            tys.extend(edit_tys);
            let parts = if f.params.iter().any(|p| p.edit) { self.split(res.clone(), &tys)? } else { vec![res.clone()] };
            let mut post_edits = parts.iter().skip(1);
            let mut post = Vec::new();
            for (p, v) in f.params.iter().zip(&vals) {
                post.push(if p.edit { (post_edits.next().cloned().ok_or("edit arity")?, p.bind.ty.clone()) } else { v.clone() });
            }
            let olds = f.params.iter().zip(&vals).filter(|(p, _)| p.edit).map(|(_, v)| v.clone());
            let result = (f.ret != FirType::Unit).then(|| (parts[0].clone(), f.ret.clone()));
            let bound: Vec<(Vec<Leaf>, FirType)> = post.into_iter().chain(olds).chain(result).collect();
            let mut guard = self.path.clone();
            guard.push(ok_args.clone());
            for c in &f.ensures {
                let (v, ok) = self.assume_clause(c, bound.clone())?;
                let mut g = guard.clone();
                g.push(ok);
                self.asserts.push(format!("(=> {} {v})", smt_and(&g)));
            }
        }
        Ok(Enc { leaves: res, ty: ret_ty, ok: ok_args })
    }

    // @sace-calls assume_clause
    // @sace-calls exprs
    /// `requires` clause `clause` of `callee` over the call's arguments.
    pub(super) fn enc_requires(&mut self, callee: &str, clause: u32, args: &[FirExpr]) -> Result<Enc, EncodeError> {
        let vs = self.exprs(args)?;
        let ok_args = smt_and(&vs.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
        let fir = self.fir;
        let f = fir.function(callee).ok_or_else(|| format!("unknown `{callee}`"))?;
        let c = f.requires.iter().find(|c| c.index == clause).ok_or("unknown requires clause")?;
        let (v, ok) = self.assume_clause(c, vs.into_iter().map(|v| (v.leaves, v.ty)).collect())?;
        Ok(Enc { leaves: vec![Leaf { term: v, sort: LeafSort::Bool }], ty: FirType::Bool, ok: smt_and(&[ok_args, ok]) })
    }

    // @sace-calls expr
    // @sace-calls exprs
    // @sace-calls fresh
    // @sace-calls fresh_value
    /// `for var in start..end`: body goals under a havocked state and `start <= var < end`.
    #[allow(clippy::many_single_char_names)]
    pub(super) fn enc_loop(&mut self, var: &FirBind, start: &FirExpr, end: &FirExpr, state: &[FirBind], init: &[FirExpr], body: &FirExpr) -> Result<Enc, EncodeError> {
        let mut es = vec![start.clone(), end.clone()];
        es.extend(init.iter().cloned());
        let vs = self.exprs(&es)?;
        let ok = smt_and(&vs.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
        let FirType::Int(w) = var.ty else { return Err("non-integer loop variable".into()) };
        self.abstracted = true;
        let i = self.fresh("i", LeafSort::Int(w));
        let (s, e) = (vs[0].leaves.first().ok_or("loop start")?.clone(), vs[1].leaves.first().ok_or("loop end")?.clone());
        let lo = self.d.prim(FirPrim::Cmp(FirCmp::Le, Some(w)), &[s, i.clone()], self.bugs)?;
        let hi = self.d.prim(FirPrim::Cmp(FirCmp::Lt, Some(w)), &[i.clone(), e], self.bugs)?;
        self.env.insert(var.var, (vec![i], var.ty.clone()));
        for b in state {
            let h = self.fresh_value("h", &b.ty)?;
            self.env.insert(b.var, (h, b.ty.clone()));
        }
        let mark = self.path.len();
        self.path.push(ok.clone());
        self.path.push(lo);
        self.path.push(hi);
        let r = self.expr(body);
        self.path.truncate(mark);
        r?;
        let ty = match state {
            [] => FirType::Unit,
            [one] => one.ty.clone(),
            many => FirType::Tuple(many.iter().map(|b| b.ty.clone()).collect()),
        };
        let out = self.fresh_value("o", &ty)?;
        Ok(Enc { leaves: out, ty, ok })
    }

    /// The type of a scalar primitive's result.
    pub(super) fn prim_ty(op: FirPrim) -> Option<FirType> {
        Some(match op {
            FirPrim::Add(w)
            | FirPrim::Wrap(_, w)
            | FirPrim::Sub(w)
            | FirPrim::Mul(w)
            | FirPrim::Div(w)
            | FirPrim::Rem(w)
            | FirPrim::Neg(w)
            | FirPrim::BitAnd(w)
            | FirPrim::BitOr(w)
            | FirPrim::BitXor(w)
            | FirPrim::BitNot(w)
            | FirPrim::Shl(w)
            | FirPrim::Shr(w)
            | FirPrim::RotL(w)
            | FirPrim::RotR(w) => FirType::Int(w),
            FirPrim::Cast { to, .. } => FirType::Int(to),
            FirPrim::DecAdd | FirPrim::DecSub | FirPrim::DecMul | FirPrim::DecNeg | FirPrim::DecFromInt(_) => FirType::Decimal,
            FirPrim::SliceLen | FirPrim::BitCount(..) => FirType::Int(IntWidth::Int64),
            FirPrim::LoopNext | FirPrim::LoopBreak | FirPrim::LoopReturn => return None,
            FirPrim::ArrayGet | FirPrim::ArraySet | FirPrim::AsSlice | FirPrim::SliceGet | FirPrim::SliceSet | FirPrim::SubSlice => return None,
            _ => FirType::Bool,
        })
    }

    // @sace-calls enc_array_get
    // @sace-calls enc_array_set
    // @sace-calls exprs
    // @sace-calls prim_ty
    // @sace-calls enc_seq_prim
    /// A primitive: aggregates here (sequences in `encode_seq`), scalars through the dialect.
    pub(super) fn enc_prim(&mut self, op: FirPrim, args: &[FirExpr]) -> Result<Enc, EncodeError> {
        let vs = self.exprs(args)?;
        let ok = smt_and(&vs.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
        let (leaves, ty) = match (op, vs.as_slice()) {
            (FirPrim::ArrayGet, [arr, i]) => self.enc_array_get(arr, i)?,
            (FirPrim::ArraySet, [arr, i, v]) => self.enc_array_set(arr, i, v)?,
            (FirPrim::SliceLen, [s]) => (vec![s.leaves.first().ok_or("slice length")?.clone()], FirType::Int(IntWidth::Int64)),
            (FirPrim::SliceIndexOk, [s, i]) => {
                let len = s.leaves.first().ok_or("slice length")?.clone();
                let idx = i.leaves.first().ok_or("slice index")?.clone();
                (vec![Leaf { term: self.d.prim(op, &[len, idx], self.bugs)?, sort: LeafSort::Bool }], FirType::Bool)
            }
            (FirPrim::SliceSet, [s, i, v]) => {
                let FirType::Slice(elem) = &s.ty else { return Err("sliceSet on a non-slice".into()) };
                let idx = i.leaves.first().ok_or("slice index")?;
                let LeafSort::Int(iw) = idx.sort else { return Err("slice index sort".into()) };
                let k = self.d.index64(&idx.term, iw);
                // Leaf zero is length. Store into each parallel array of element fields.
                let mut leaves = s.leaves.clone();
                let fields = leaves.get_mut(1..).ok_or("slice length")?;
                if **elem != v.ty || fields.len() != v.leaves.len() {
                    return Err("sliceSet element layout".into());
                }
                for (a, x) in fields.iter_mut().zip(&v.leaves) {
                    a.term = format!("(store {} {k} {})", a.term, x.term);
                }
                (leaves, s.ty.clone())
            }
            (FirPrim::SliceGet, [s, i]) => {
                let FirType::Slice(elem) = &s.ty else { return Err("sliceGet on a non-slice".into()) };
                let idx = i.leaves.first().ok_or("slice index")?;
                let LeafSort::Int(iw) = idx.sort else { return Err("slice index sort".into()) };
                let k = self.d.index64(&idx.term, iw);
                let leaves = s.leaves.iter().skip(1).map(|a| Leaf { term: format!("(select {} {k})", a.term), sort: match a.sort { LeafSort::Arr(Some(w)) => LeafSort::Int(w), _ => LeafSort::Bool } }).collect();
                (leaves, (**elem).clone())
            }
            (FirPrim::AsSlice | FirPrim::SubSlice | FirPrim::SubSliceOk, _) => return Err(format!("{op:?} is not encoded yet")),
            (FirPrim::SeqLen | FirPrim::SeqIndexOk | FirPrim::SeqGet | FirPrim::SeqSet | FirPrim::SeqPush | FirPrim::SeqSliceOk | FirPrim::SeqSlice | FirPrim::SeqEq, _) => {
                self.enc_seq_prim(op, &vs, &ok)?
            }
            _ => {
                // Never compare only the first field (or the tag alone) of a product.
                if matches!(op, FirPrim::Cmp(_, None)) && vs.iter().any(|v| v.ty != FirType::Bool) {
                    return Err("structural equality requires aggregate encoding".into());
                }
                let scalars: Vec<Leaf> = vs.iter().map(|v| v.leaves.first().cloned().ok_or("scalar operand")).collect::<Result<_, _>>()?;
                let ty = Self::prim_ty(op).ok_or("aggregate primitive")?;
                let sort = match &ty {
                    FirType::Int(w) => LeafSort::Int(*w),
                    FirType::Decimal => LeafSort::Dec,
                    _ => LeafSort::Bool,
                };
                (vec![Leaf { term: self.d.prim(op, &scalars, self.bugs)?, sort }], ty)
            }
        };
        Ok(Enc { leaves, ty, ok })
    }

    /// Element type, element leaf count, and length of a fixed array value.
    fn array_shape(&self, arr: &Enc) -> Result<(FirType, usize, usize), EncodeError> {
        let FirType::Array(elem, n) = &arr.ty else { return Err("index into a non-array".into()) };
        Ok(((**elem).clone(), layout(self.fir, elem)?.len(), *n))
    }

    /// `(= i k)` for an index leaf and element number `k` (`None` when `k` is out of `i`'s range).
    fn index_is(&self, i: &Leaf, k: usize) -> Option<String> {
        let LeafSort::Int(w) = i.sort else { return None };
        let k = i128::try_from(k).ok().filter(|k| w.in_range(*k))?;
        Some(format!("(= {} {})", i.term, self.d.lit(k, w)))
    }

    // @sace-calls array_shape
    // @sace-calls index_is
    fn enc_array_get(&self, arr: &Enc, i: &Enc) -> Result<(Vec<Leaf>, FirType), EncodeError> {
        let (elem, k, n) = self.array_shape(arr)?;
        let idx = i.leaves.first().ok_or("array index")?;
        let mut out = Vec::with_capacity(k);
        for j in 0..k {
            let last = arr.leaves.get((n.saturating_sub(1)) * k + j).ok_or("array leaf")?;
            let mut term = last.term.clone();
            for e in (0..n.saturating_sub(1)).rev() {
                if let Some(c) = self.index_is(idx, e) {
                    term = format!("(ite {c} {} {term})", arr.leaves[e * k + j].term);
                }
            }
            out.push(Leaf { term, sort: last.sort });
        }
        Ok((out, elem))
    }

    // @sace-calls array_shape
    // @sace-calls index_is
    fn enc_array_set(&self, arr: &Enc, i: &Enc, v: &Enc) -> Result<(Vec<Leaf>, FirType), EncodeError> {
        let (_, k, n) = self.array_shape(arr)?;
        let idx = i.leaves.first().ok_or("array index")?;
        let mut out = arr.leaves.clone();
        let by_elem: BTreeMap<usize, String> = (0..n).filter_map(|e| self.index_is(idx, e).map(|c| (e, c))).collect();
        for (e, c) in by_elem {
            for j in 0..k {
                out[e * k + j].term = format!("(ite {c} {} {})", v.leaves[j].term, arr.leaves[e * k + j].term);
            }
        }
        Ok((out, arr.ty.clone()))
    }
}

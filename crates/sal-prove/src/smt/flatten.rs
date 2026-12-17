//! Structural `FIR` -> SMT encoding, generic over a [`Dialect`].
//!
//! [`Encoder::expr`] turns an expression into an [`Enc`]: its flattened leaves, its type, and
//! `ok`, the condition under which evaluating it does not trap. A *path* stack holds what is
//! known at the current point (enclosing branch conditions, and the `ok` / truth of every check
//! and sibling evaluated before), so a [`Goal`] at a check is exactly "the path holds, the
//! condition evaluates without trapping, yet it is false". Short-circuit `and` / `or` are
//! `Ite`s, so a right operand's goals are guarded by the left operand.

use super::{DEC_NEEDS_LIA, Dialect, EncodeError, EncoderBugs, Leaf, LeafSort, SmtLogic, layout, leaf_sort_text};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirCmp, FirExpr, FirLit, FirModule, FirPattern, FirPrim, FirType, FirVar, SiteId, dec_fixed_text};
use std::collections::BTreeMap;

/// One check obligation: `path` (conjuncts) implies `cond`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Goal {
    pub site: SiteId,
    pub path: Vec<String>,
    pub cond: String,
}

/// An encoded value: leaves, type, and its no-trap condition.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Enc {
    pub leaves: Vec<Leaf>,
    pub ty: FirType,
    pub ok: String,
}

/// Conjunction of `terms` (`true` when empty; `true` conjuncts dropped).
#[must_use]
pub fn smt_and(terms: &[String]) -> String {
    let parts: Vec<&String> = terms.iter().filter(|t| t.as_str() != "true").collect();
    match parts.as_slice() {
        [] => "true".to_string(),
        [one] => (*one).clone(),
        many => format!("(and {})", many.iter().map(|s| s.as_str()).collect::<Vec<_>>().join(" ")),
    }
}

/// `(ite c a b)`, simplified when `a == b`.
#[must_use]
pub fn smt_ite(c: &str, a: &str, b: &str) -> String {
    if a == b { a.to_string() } else { format!("(ite {c} {a} {b})") }
}

/// The encoding state of one context (one set of declarations and assumptions).
pub struct Encoder<'f> {
    pub fir: &'f FirModule,
    pub d: &'f dyn Dialect,
    pub bugs: EncoderBugs,
    pub decls: Vec<String>,
    pub asserts: Vec<String>,
    pub goals: Vec<Goal>,
    pub env: BTreeMap<FirVar, (Vec<Leaf>, FirType)>,
    pub path: Vec<String>,
    /// Record goals at checks (`false` while inlining a callee or assuming a clause).
    pub goal_mode: bool,
    /// Inlining depth.
    pub depth: u32,
    /// An opaque call or a loop was over-approximated (a model may be spurious).
    pub abstracted: bool,
    next: u32,
}

impl<'f> Encoder<'f> {
    #[must_use]
    pub fn new(fir: &'f FirModule, d: &'f dyn Dialect, bugs: EncoderBugs) -> Self {
        Self { fir, d, bugs, decls: Vec::new(), asserts: Vec::new(), goals: Vec::new(), env: BTreeMap::new(), path: Vec::new(), goal_mode: true, depth: 0, abstracted: false, next: 0 }
    }

    // @sace-calls dec_domain
    /// A fresh unconstrained constant of `sort` (named `<stem><n>`), with its domain constraint.
    // @sace-calls leaf_sort_text
    pub fn fresh(&mut self, stem: &str, sort: LeafSort) -> Leaf {
        let name = format!("{stem}{}", self.next);
        self.next += 1;
        self.decls.push(format!("(declare-const {name} {})", leaf_sort_text(self.d, sort)));
        if let LeafSort::Int(w) = sort
            && let Some(c) = self.d.domain(&name, w)
        {
            self.asserts.push(c);
        }
        if sort == LeafSort::Dec
            && let Some(c) = self.d.dec_domain(&name)
        {
            self.asserts.push(c);
        }
        Leaf { term: name, sort }
    }

    // @sace-calls fresh
    // @sace-calls well_formed
    // @sace-calls seq_dialect
    /// Fresh constants for every leaf of `ty` (constrained to a well-formed value).
    ///
    /// # Errors
    /// See [`layout`].
    pub fn fresh_value(&mut self, stem: &str, ty: &FirType) -> Result<Vec<Leaf>, EncodeError> {
        let sorts = layout(self.fir, ty)?;
        if self.d.logic() == SmtLogic::Bv && sorts.contains(&LeafSort::Dec) {
            return Err(DEC_NEEDS_LIA.to_string());
        }
        self.seq_dialect(ty)?;
        let leaves: Vec<Leaf> = sorts.into_iter().map(|s| self.fresh(stem, s)).collect();
        self.well_formed(ty, &leaves)?;
        Ok(leaves)
    }

    // @sace-calls well_formed
    /// Asserts that `leaves` hold a well-formed value of `ty` (every runtime value is): each
    /// choice tag names a variant, each slice / sequence length is non-negative, and each
    /// sequence offset is `0`.
    fn well_formed(&mut self, ty: &FirType, leaves: &[Leaf]) -> Result<(), EncodeError> {
        let i64s = LeafSort::Int(IntWidth::Int64);
        let cmp = |d: &dyn Dialect, c: FirCmp, a: &Leaf, v: i128| d.prim(FirPrim::Cmp(c, Some(IntWidth::Int64)), &[a.clone(), Leaf { term: d.lit(v, IntWidth::Int64), sort: i64s }], EncoderBugs::default());
        let parts: Vec<FirType> = match ty {
            FirType::Choice(n) => {
                let c = self.fir.choices.get(n).ok_or_else(|| format!("unknown choice {n}"))?;
                let tag = leaves.first().ok_or("choice layout")?;
                let alts = c.variants.iter().map(|v| cmp(self.d, FirCmp::Eq, tag, i128::from(v.tag))).collect::<Result<Vec<_>, _>>()?;
                self.asserts.push(if alts.len() == 1 { alts.concat() } else { format!("(or {})", alts.join(" ")) });
                let fields = c.variants.iter().flat_map(|v| v.fields.iter().map(|(_, t)| t.clone()));
                std::iter::once(FirType::Int(IntWidth::Int64)).chain(fields).collect()
            }
            FirType::Slice(_) | FirType::List(_) | FirType::Bytes | FirType::String => {
                let len = leaves.first().ok_or("slice layout")?;
                self.asserts.push(cmp(self.d, FirCmp::Ge, len, 0)?);
                if let (Some(off), false) = (leaves.get(1), matches!(ty, FirType::Slice(_))) {
                    self.asserts.push(cmp(self.d, FirCmp::Eq, off, 0)?);
                }
                return Ok(());
            }
            FirType::Record(n) => self.fir.records.get(n).ok_or_else(|| format!("unknown record {n}"))?.fields.iter().map(|(_, t)| t.clone()).collect(),
            FirType::Tuple(ts) => ts.clone(),
            FirType::Array(t, n) => vec![(**t).clone(); *n],
            _ => return Ok(()),
        };
        let mut off = 0;
        for t in &parts {
            let n = layout(self.fir, t)?.len();
            let chunk = leaves.get(off..off + n).ok_or("layout mismatch")?;
            self.well_formed(t, chunk)?;
            off += n;
        }
        Ok(())
    }

    // @sace-calls lia_is_lit
    /// Names a compound term with a `define-fun`. Atoms and negative integer literals (`(- 5)`)
    /// are kept as they are, so `lia_prim` still sees `x * (-0.05)` as a linear literal product.
    pub fn define(&mut self, leaf: Leaf) -> Leaf {
        if !leaf.term.contains(' ') || super::encode_lia::lia_is_lit(&leaf.term) {
            return leaf;
        }
        let name = format!("x{}", self.next);
        self.next += 1;
        self.decls.push(format!("(define-fun {name} () {} {})", leaf_sort_text(self.d, leaf.sort), leaf.term));
        Leaf { term: name, sort: leaf.sort }
    }

    // @sace-calls dec_lit
    // @sace-calls fresh
    // @sace-calls seq_dialect
    // @sace-calls seq_zero
    /// The all-zero leaves of `ty` (fresh slice element arrays; the empty sequence of a sequence).
    ///
    /// # Errors
    /// See [`layout`].
    pub fn zero(&mut self, ty: &FirType) -> Result<Vec<Leaf>, EncodeError> {
        self.seq_dialect(ty)?;
        if let Some(empty) = self.seq_zero(ty) { return empty; }
        let sorts = layout(self.fir, ty)?;
        sorts
            .into_iter()
            .map(|s| {
                Ok(match s {
                    LeafSort::Bool => Leaf { term: "false".into(), sort: s },
                    LeafSort::Int(w) => Leaf { term: self.d.lit(0, w), sort: s },
                    LeafSort::Dec => Leaf { term: self.d.dec_lit("0")?, sort: s },
                    LeafSort::Arr(_) => self.fresh("z", s),
                })
            })
            .collect()
    }

    /// Splits `leaves` into consecutive chunks for `tys`.
    ///
    /// # Errors
    /// A leaf count mismatch (an encoder invariant violation).
    pub fn split(&self, mut leaves: Vec<Leaf>, tys: &[FirType]) -> Result<Vec<Vec<Leaf>>, EncodeError> {
        let mut out = Vec::with_capacity(tys.len());
        for t in tys {
            let n = layout(self.fir, t)?.len();
            if n > leaves.len() {
                return Err("leaf count mismatch".to_string());
            }
            let rest = leaves.split_off(n);
            out.push(leaves);
            leaves = rest;
        }
        Ok(out)
    }

    /// Leaf offset and type of `field` in record `rec`.
    fn field_slot(&self, rec: &str, field: &str) -> Result<(usize, FirType), EncodeError> {
        let r = self.fir.records.get(rec).ok_or_else(|| format!("unknown record {rec}"))?;
        let mut off = 0;
        for (n, t) in &r.fields {
            if n == field {
                return Ok((off, t.clone()));
            }
            off += layout(self.fir, t)?.len();
        }
        Err(format!("no field {rec}.{field}"))
    }

    // @sace-calls expr
    /// Evaluates `es` left to right, each under the `ok` of the ones before it.
    pub(super) fn exprs(&mut self, es: &[FirExpr]) -> Result<Vec<Enc>, EncodeError> {
        let mark = self.path.len();
        let mut out = Vec::with_capacity(es.len());
        for e in es {
            let v = self.expr(e)?;
            self.path.push(v.ok.clone());
            out.push(v);
        }
        self.path.truncate(mark);
        Ok(out)
    }

    // @sace-calls dec_lit
    // @sace-calls dec_fixed_text
    // @sace-calls exprs
    // @sace-calls define
    // @sace-calls zero
    // @sace-calls split
    // @sace-calls field_slot
    // @sace-calls enc_ite
    // @sace-calls enc_match
    // @sace-calls enc_call
    // @sace-calls enc_requires
    // @sace-calls enc_ctor
    // @sace-calls enc_prim
    // @sace-calls enc_loop
    // @sace-calls enc_let_link
    // @sace-calls enc_check_link
    // @sace-calls enc_unwind
    /// Encodes `e`. A straight-line `let` / `check` / `ret` chain (one link per sequential
    /// statement) is encoded in a loop, each link's path mark and `ok` terms kept on a heap
    /// stack and conjoined innermost-first afterwards, so long bodies never grow the Rust stack.
    ///
    /// # Errors
    /// A construct or primitive outside the dialect.
    pub fn expr(&mut self, e: &FirExpr) -> Result<Enc, EncodeError> {
        let t = |leaves: Vec<Leaf>, ty: FirType| Ok(Enc { leaves, ty, ok: "true".into() });
        let (mut e, mut links) = (e, Vec::new());
        let node = loop {
            e = match e {
                FirExpr::Let { binds, value, body } => {
                    links.push(self.enc_let_link(binds, value)?);
                    body
                }
                FirExpr::Check { site, cond, then, .. } => {
                    links.push(self.enc_check_link(*site, cond)?);
                    then
                }
                FirExpr::Ret(x) => x,
                _ => break e,
            };
        };
        let r = match node {
            FirExpr::Lit(FirLit::Unit) => t(Vec::new(), FirType::Unit),
            FirExpr::Lit(FirLit::Bool(b)) => t(vec![Leaf { term: b.to_string(), sort: LeafSort::Bool }], FirType::Bool),
            FirExpr::Lit(FirLit::Int(v, w)) => t(vec![Leaf { term: self.d.lit(*v, *w), sort: LeafSort::Int(*w) }], FirType::Int(*w)),
            FirExpr::Lit(FirLit::Dec(m, s)) => {
                let fixed = dec_fixed_text(*m, *s).ok_or("a `Decimal` literal with scale above 28")?;
                t(vec![Leaf { term: self.d.dec_lit(&fixed)?, sort: LeafSort::Dec }], FirType::Decimal)
            }
            FirExpr::Var(v) => {
                let (leaves, ty) = self.env.get(v).cloned().ok_or_else(|| format!("unbound v{}", v.0))?;
                t(leaves, ty)
            }
            FirExpr::Default(ty) => {
                let z = self.zero(ty)?;
                t(z, ty.clone())
            }
            FirExpr::Let { .. } | FirExpr::Check { .. } | FirExpr::Ret(_) => Err("unlinked statement chain".into()),
            FirExpr::Ite { cond, then_e, else_e } => self.enc_ite(cond, then_e, else_e),
            FirExpr::Match { scrutinee, arms } => self.enc_match(scrutinee, arms),
            FirExpr::Call { callee, args } => self.enc_call(callee, args),
            FirExpr::Requires { callee, clause, args } => self.enc_requires(callee, *clause, args),
            FirExpr::Ctor { ty, variant, fields } => self.enc_ctor(ty, variant.as_ref(), fields),
            FirExpr::Field { base, field } => {
                let b = self.expr(base)?;
                let FirType::Record(rec) = &b.ty else { return Err("field of a non-record".into()) };
                let (off, fty) = self.field_slot(rec, field)?;
                let n = layout(self.fir, &fty)?.len();
                let leaves = b.leaves.get(off..off + n).ok_or("field slot")?.to_vec();
                Ok(Enc { leaves, ty: fty, ok: b.ok })
            }
            FirExpr::With { base, field, value } => {
                let vs = self.exprs(&[(**base).clone(), (**value).clone()])?;
                let [b, v] = <[Enc; 2]>::try_from(vs).map_err(|_| "with arity")?;
                let FirType::Record(rec) = &b.ty else { return Err("with on a non-record".into()) };
                let (off, _) = self.field_slot(rec, field)?;
                let mut leaves = b.leaves;
                leaves.splice(off..off + v.leaves.len(), v.leaves);
                Ok(Enc { leaves, ty: b.ty, ok: smt_and(&[b.ok, v.ok]) })
            }
            FirExpr::Tuple(es) | FirExpr::Array(es) => {
                let vs = self.exprs(es)?;
                let ok = smt_and(&vs.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
                let ty = match (e, vs.first()) {
                    (FirExpr::Array(_), Some(first)) => FirType::Array(Box::new(first.ty.clone()), vs.len()),
                    (FirExpr::Array(_), None) => return Err("empty array literal".into()),
                    _ => FirType::Tuple(vs.iter().map(|v| v.ty.clone()).collect()),
                };
                Ok(Enc { leaves: vs.into_iter().flat_map(|v| v.leaves).collect(), ty, ok })
            }
            FirExpr::Prim { op, args } => self.enc_prim(*op, args),
            FirExpr::Forall { .. } | FirExpr::Exists { .. } | FirExpr::While { .. } => Err("specification loop or quantifier".into()),
            FirExpr::ForRange { invariants, .. } if !invariants.is_empty() => Err("specification loop or quantifier".into()),
            FirExpr::ForRange { var, start, end, state, init, body, .. } => self.enc_loop(var, start, end, state, init, body),
        }?;
        Ok(self.enc_unwind(links, r))
    }

    // @sace-calls expr
    /// `if cond then a else b` (with the planted eager-`and` bug when enabled).
    fn enc_ite(&mut self, cond: &FirExpr, then_e: &FirExpr, else_e: &FirExpr) -> Result<Enc, EncodeError> {
        let c = self.expr(cond)?;
        let cv = c.leaves.first().map(|l| l.term.clone()).ok_or("non-Bool condition")?;
        let mark = self.path.len();
        self.path.push(c.ok.clone());
        let eager = self.bugs.eager_and && matches!(else_e, FirExpr::Lit(FirLit::Bool(false)));
        if !eager {
            self.path.push(cv.clone());
        }
        let a = self.expr(then_e)?;
        self.path.truncate(mark + 1);
        self.path.push(format!("(not {cv})"));
        let b = self.expr(else_e)?;
        self.path.truncate(mark);
        if a.leaves.len() != b.leaves.len() {
            return Err("branch leaf mismatch".into());
        }
        let leaves = a.leaves.iter().zip(&b.leaves).map(|(x, y)| Leaf { term: smt_ite(&cv, &x.term, &y.term), sort: x.sort }).collect();
        Ok(Enc { leaves, ty: a.ty, ok: smt_and(&[c.ok, smt_ite(&cv, &a.ok, &b.ok)]) })
    }

    // @sace-calls bind_payload
    // @sace-calls expr
    /// `match`: arm conditions on the tag (or value), payload binders over the matched
    /// variant's leaves, and an `ite` chain of the arm values.
    // @sace-calls fresh_value
    fn enc_match(&mut self, scrutinee: &FirExpr, arms: &[sal_mir::fir::FirArm]) -> Result<Enc, EncodeError> {
        let s = self.expr(scrutinee)?;
        let mark = self.path.len();
        self.path.push(s.ok.clone());
        let head = s.leaves.first().map(|l| l.term.clone()).ok_or("match on a unit value")?;
        let mut taken: Vec<String> = Vec::new();
        let mut outs: Vec<(String, Enc)> = Vec::new();
        for arm in arms {
            let cond = match (&arm.pattern, &s.ty) {
                (FirPattern::Wildcard, _) => "true".to_string(),
                (FirPattern::Bool(b), _) => if *b { head.clone() } else { format!("(not {head})") },
                (FirPattern::Int(n), FirType::Int(w)) => format!("(= {head} {})", self.d.lit(*n, *w)),
                (FirPattern::Variant { tag, binds, name }, FirType::Choice(c)) => {
                    self.bind_payload(c, name, binds, &s.leaves)?;
                    format!("(= {head} {})", self.d.lit(i128::from(*tag), IntWidth::Int64))
                }
                _ => return Err("ill-typed match pattern".into()),
            };
            let guard = smt_and(&[cond.clone(), smt_and(&taken.iter().map(|t| format!("(not {t})")).collect::<Vec<_>>())]);
            self.path.truncate(mark + 1);
            self.path.push(guard.clone());
            outs.push((guard, self.expr(&arm.body)?));
            taken.push(cond);
        }
        self.path.truncate(mark);
        let (_, last) = outs.pop().ok_or("match without arms")?;
        let mut acc = last;
        while let Some((g, e)) = outs.pop() {
            let leaves = e.leaves.iter().zip(&acc.leaves).map(|(x, y)| Leaf { term: smt_ite(&g, &x.term, &y.term), sort: x.sort }).collect();
            acc = Enc { leaves, ty: e.ty, ok: smt_ite(&g, &e.ok, &acc.ok) };
        }
        Ok(Enc { ok: smt_and(&[s.ok, acc.ok]), ..acc })
    }

    /// Binds the payload binders of variant `variant` of choice `c` to its leaves in `all`.
    fn bind_payload(&mut self, c: &str, variant: &str, binds: &[(String, sal_mir::fir::FirBind)], all: &[Leaf]) -> Result<(), EncodeError> {
        let ch = self.fir.choices.get(c).ok_or_else(|| format!("unknown choice {c}"))?;
        let mut off = 1;
        for v in &ch.variants {
            for (fname, fty) in &v.fields {
                let n = layout(self.fir, fty)?.len();
                if v.name == variant
                    && let Some((_, b)) = binds.iter().find(|(f, _)| f == fname)
                {
                    let leaves = all.get(off..off + n).ok_or("payload slot")?.to_vec();
                    self.env.insert(b.var, (leaves, b.ty.clone()));
                }
                off += n;
            }
        }
        Ok(())
    }

    // @sace-calls exprs
    // @sace-calls zero
    /// Record or variant constructor (fields evaluated in source order, laid out in
    /// declaration order; other variants' payloads are zero).
    fn enc_ctor(&mut self, ty: &FirType, variant: Option<&(String, i64)>, fields: &[(String, FirExpr)]) -> Result<Enc, EncodeError> {
        let es: Vec<FirExpr> = fields.iter().map(|(_, e)| e.clone()).collect();
        let vals = self.exprs(&es)?;
        let ok = smt_and(&vals.iter().map(|v| v.ok.clone()).collect::<Vec<_>>());
        let by_name: BTreeMap<&str, &Enc> = fields.iter().map(|(n, _)| n.as_str()).zip(&vals).collect();
        let pick = |n: &str| by_name.get(n).map(|e| e.leaves.clone()).ok_or_else(|| format!("missing field {n}"));
        let mut leaves = Vec::new();
        match (ty, variant) {
            (FirType::Record(r), None) => {
                let rec = self.fir.records.get(r).ok_or_else(|| format!("unknown record {r}"))?;
                for (n, _) in &rec.fields {
                    leaves.extend(pick(n)?);
                }
            }
            (FirType::Choice(c), Some((vname, tag))) => {
                let ch = self.fir.choices.get(c).ok_or_else(|| format!("unknown choice {c}"))?.clone();
                leaves.push(Leaf { term: self.d.lit(i128::from(*tag), IntWidth::Int64), sort: LeafSort::Int(IntWidth::Int64) });
                for v in &ch.variants {
                    for (n, fty) in &v.fields {
                        if &v.name == vname { leaves.extend(pick(n)?) } else { leaves.extend(self.zero(fty)?) }
                    }
                }
            }
            _ => return Err("constructor of a non-aggregate".into()),
        }
        Ok(Enc { leaves, ty: ty.clone(), ok })
    }

}

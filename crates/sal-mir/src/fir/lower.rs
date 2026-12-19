//! `SAL-MIR` statements -> `FIR` expressions: SSA renaming of mutable locals, join points for
//! branches that assign outer locals, `for` folds, and continuation-passing for branches that
//! `return`.

use super::expr::{Builder, Env, fir_type};
use super::{FirBind, FirChoice, FirClause, FirError, FirExpr, FirFn, FirLaw, FirLit, FirParam, FirPattern, FirPrim, FirRecord, FirType, FirVariant, FirVar};
use crate::mir::sites::{SiteKind, SiteNumbering, SitePart, site_addr};
use crate::mir::{MirFunction, MirStmt, MirType};
use crate::spec::{MirLaw, SpecModule};
use crate::trap::TrapCode;
use sal_core::ast::ParamMode;
use std::collections::BTreeMap;

/// Per-function lowering state.
pub(super) struct FnCx<'s> {
    pub spec: &'s SpecModule,
    pub fn_name: String,
    pub sites: SiteNumbering,
    next_var: u32,
    /// `> 0` while lowering a conditionally evaluated operand (`and` / `or` right side).
    pub cond_depth: u32,
    /// `edit` parameters of the function or clause being lowered (returned after the result).
    edits: Vec<String>,
    /// Whole-array mutable view temporaries and their backing local.
    views: BTreeMap<String, String>,
    /// The MIR function whose body is being lowered (the owner, or one clause predicate), and
    /// per such function the locals that may share a sequence handle (`seq.rs`), once computed.
    pub seq_scope: String,
    pub seq_shared: BTreeMap<String, std::collections::BTreeSet<String>>,
}

/// What a statement sequence yields when it falls off its end.
pub(super) enum Tail<'t> {
    /// Function end (only `Unit` functions fall through; MIR adds the explicit `return`).
    Ret,
    /// Branch / loop-body join: the current values of these outer locals.
    Join(&'t [String]),
    /// A loop with explicit control flow, yielding a tagged state or result.
    Step(&'t [String]),
}

pub(super) fn unsupported(fn_name: &str, feature: impl Into<String>) -> FirError {
    FirError::Unsupported { feature: feature.into(), fn_name: fn_name.to_string() }
}

pub(super) fn internal(fn_name: &str, message: impl Into<String>) -> FirError {
    FirError::Internal { fn_name: fn_name.to_string(), message: message.into() }
}

/// One value for one binder, `Unit` for none, a `Tuple` otherwise.
pub(super) fn fir_pack(mut values: Vec<FirExpr>) -> FirExpr {
    match values.len() {
        0 => FirExpr::Lit(FirLit::Unit),
        1 => values.remove(0),
        _ => FirExpr::Tuple(values),
    }
}

// @sace-calls site_addr
// @sace-calls walk_fn
// @sace-calls ensures_site
/// Contract-aware site numbering of `name` (see [`super::fn_obligation_sites`]).
pub(super) fn fir_number_sites(spec: &SpecModule, name: &str) -> Result<SiteNumbering, FirError> {
    let f = spec.mir.function(name).ok_or_else(|| FirError::UnknownFunction(name.to_string()))?;
    let requires_of = |callee: &str| spec.requires_count(callee);
    let mut n = SiteNumbering::default();
    let contract = spec.contract(name);
    for (i, pred) in contract.iter().flat_map(|c| c.requires.iter()).enumerate() {
        let pred = spec.mir.function(pred).ok_or_else(|| FirError::UnknownFunction(pred.clone()))?;
        n.walk_fn(pred, SitePart::Requires(fir_u32(i)), &requires_of);
    }
    n.walk_fn(f, SitePart::Body, &requires_of);
    for (i, pred) in contract.iter().flat_map(|c| c.ensures.iter()).enumerate() {
        let pred = spec.mir.function(pred).ok_or_else(|| FirError::UnknownFunction(pred.clone()))?;
        n.walk_fn(pred, SitePart::Ensures(fir_u32(i)), &requires_of);
        n.ensures_site(site_addr(pred), fir_u32(i));
    }
    Ok(n)
}

pub(super) fn fir_u32(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

// @sace-calls ty
// @sace-calls lookup
// @sace-calls site_addr
// @sace-calls fir_number_sites
// @sace-calls fir_clause
// @sace-calls fir_bind_params
// @sace-calls fir_seq
// @sace-calls fir_pure
// @sace-calls fir_old_snapshots
/// Lower function `name` with its contract clauses.
pub(super) fn fir_lower_fn(spec: &SpecModule, name: &str) -> Result<FirFn, FirError> {
    let f = spec.mir.function(name).ok_or_else(|| FirError::UnknownFunction(name.to_string()))?;
    if !spec.fir_pure(f) {
        let fx = spec.declared_effects.get(&f.name).cloned().unwrap_or_default();
        return Err(unsupported(name, format!("a function declaring `effects {fx}` (FIR allows only `alloc`; disallowed: {}): FIR verifies pure and `effects [alloc]` functions, so extract the pure / `effects [alloc]` core into a helper function and prove that", fx.effects.iter().filter(|e| *e != "alloc").map(|e| format!("`{e}`")).collect::<Vec<_>>().join(", "))));
    }
    super::seq::fir_old_snapshots(spec, f)?;
    let sites = fir_number_sites(spec, name)?;
    let mut cx = FnCx { spec, fn_name: name.to_string(), sites, next_var: 0, cond_depth: 0, edits: Vec::new(), views: BTreeMap::new(), seq_scope: name.to_string(), seq_shared: BTreeMap::new() };
    let (params, env) = cx.fir_bind_params(f)?;
    let ret = cx.ty(&f.ret)?;
    let (mut requires, mut ensures) = (Vec::new(), Vec::new());
    if let Some(c) = spec.contract(name) {
        for (i, pred) in c.requires.iter().enumerate() {
            requires.push(cx.fir_clause(pred, fir_u32(i), None)?);
        }
        for (i, pred) in c.ensures.iter().enumerate() {
            let anchor = spec.mir.function(pred).map(site_addr).unwrap_or_default();
            let site = cx.sites.lookup((anchor, SiteKind::Ensures, fir_u32(i)));
            ensures.push(cx.fir_clause(pred, fir_u32(i), site)?);
        }
    }
    cx.edits = f.params.iter().filter(|p| p.mode == ParamMode::Edit).map(|p| p.name.clone()).collect();
    let body = cx.fir_seq(&[&f.body], env, &Tail::Ret)?;
    Ok(FirFn { name: name.to_string(), params, ret, requires, ensures, body, sites: cx.sites.sites, has_target_overrides: spec.target_overridden.contains(name) })
}

// @sace-calls site_addr
// @sace-calls lookup
// @sace-calls fir_clause
// @sace-calls fir_bind_params
// @sace-calls fir_pure
/// Lower `law`: its clause predicates (sites: `requires` clauses, then `ensures` clauses).
pub(super) fn fir_lower_law(spec: &SpecModule, law: &MirLaw) -> Result<FirLaw, FirError> {
    let pred = |p: &String| spec.mir.function(p).ok_or_else(|| FirError::UnknownFunction(p.clone()));
    let requires_of = |callee: &str| spec.requires_count(callee);
    let mut n = SiteNumbering::default();
    for (i, p) in law.requires.iter().enumerate() {
        n.walk_fn(pred(p)?, SitePart::Requires(fir_u32(i)), &requires_of);
    }
    for (i, p) in law.ensures.iter().enumerate() {
        let f = pred(p)?;
        n.walk_fn(f, SitePart::Ensures(fir_u32(i)), &requires_of);
        n.ensures_site(site_addr(f), fir_u32(i));
    }
    let first = law.requires.first().or(law.ensures.first()).ok_or_else(|| internal(&law.name, "a law without clauses"))?;
    if law.requires.iter().chain(&law.ensures).any(|p| spec.mir.function(p).is_some_and(|f| !spec.fir_pure(f))) {
        return Err(unsupported(&law.name, "an effectful law clause"));
    }
    let mut cx = FnCx { spec, fn_name: law.name.clone(), sites: n, next_var: 0, cond_depth: 0, edits: Vec::new(), views: BTreeMap::new(), seq_scope: law.name.clone(), seq_shared: BTreeMap::new() };
    let (params, _) = cx.fir_bind_params(pred(first)?)?;
    let mut requires = Vec::new();
    for (i, p) in law.requires.iter().enumerate() {
        requires.push(cx.fir_clause(p, fir_u32(i), None)?);
    }
    let mut ensures = Vec::new();
    for (i, p) in law.ensures.iter().enumerate() {
        let site = cx.sites.lookup((site_addr(pred(p)?), SiteKind::Ensures, fir_u32(i)));
        ensures.push(cx.fir_clause(p, fir_u32(i), site)?);
    }
    let params = params.into_iter().map(|p| p.bind).collect();
    Ok(FirLaw { name: law.name.clone(), params, requires, ensures, proof: law.proof.clone(), sites: cx.sites.sites })
}

impl FnCx<'_> {
    // @sace-calls ty
    pub(super) fn fresh(&mut self, ty: FirType, hint: &str) -> FirBind {
        let var = FirVar(self.next_var);
        self.next_var += 1;
        FirBind { var, ty, hint: hint.to_string() }
    }

    // @sace-calls fir_type
    // @sace-calls fir_own_type_gap
    /// The `FIR` type of `ty`; an `Own` box in it whose payload has no exact value fails closed.
    pub(super) fn ty(&self, ty: &MirType) -> Result<FirType, FirError> {
        if let Some(gap) = super::adt::fir_own_type_gap(self.spec, ty, false) { return Err(unsupported(&self.fn_name, gap)); }
        fir_type(ty).map_err(|feature| unsupported(&self.fn_name, feature))
    }

    // @sace-calls ty
    // @sace-calls fresh
    // @sace-calls fir_own_type_gap
    /// Binds `f`'s parameters; a secret-qualified one holding an `Own` box (`Own<Secret<Int>>`) fails closed.
    fn fir_bind_params(&mut self, f: &MirFunction) -> Result<(Vec<FirParam>, Env), FirError> {
        let mut env = Env::new();
        let mut params = Vec::new();
        for p in &f.params {
            let secret = self.spec.mir.scrubs.place_qual(&f.name, &p.name, &[]).has_secret();
            if let Some(gap) = super::adt::fir_own_type_gap(self.spec, &p.ty, secret) { return Err(unsupported(&self.fn_name, gap)); }
            let bind = self.fresh(self.ty(&p.ty)?, &p.name);
            env.insert(p.name.clone(), (bind.var, bind.ty.clone()));
            params.push(FirParam { bind, edit: p.mode == ParamMode::Edit });
        }
        Ok((params, env))
    }

    // @sace-calls fir_bind_params
    // @sace-calls fir_seq
    /// One clause predicate as a closed [`FirClause`].
    fn fir_clause(&mut self, pred: &str, index: u32, site: Option<super::SiteId>) -> Result<FirClause, FirError> {
        let f = self.spec.mir.function(pred).ok_or_else(|| FirError::UnknownFunction(pred.to_string()))?;
        let (params, env) = self.fir_bind_params(f)?;
        let owner = std::mem::replace(&mut self.seq_scope, pred.to_string());
        let body = self.fir_seq(&[&f.body], env, &Tail::Ret);
        self.seq_scope = owner;
        Ok(FirClause { index, site, params: params.into_iter().map(|p| p.bind).collect(), body: body? })
    }

    /// `Ret` of `value`, with the current `edit` parameter values appended.
    fn fir_ret(&self, value: FirExpr, env: &Env) -> Result<FirExpr, FirError> {
        if self.edits.is_empty() {
            return Ok(FirExpr::Ret(Box::new(value)));
        }
        let mut parts = vec![value];
        for p in &self.edits {
            let (var, _) = env.get(p).ok_or_else(|| internal(&self.fn_name, format!("edit parameter `{p}` unbound")))?;
            parts.push(FirExpr::Var(*var));
        }
        Ok(FirExpr::Ret(Box::new(FirExpr::Tuple(parts))))
    }

    // @sace-calls fir_join_value
    // @sace-calls fir_ret
    // @sace-calls fir_stmt
    // @sace-calls wrap
    /// Lower the statement sequence `seq` (current block first, then enclosing continuations).
    /// Iterative over sequential statements (one shared [`Builder`]), so only real nesting
    /// recurses: thousands of sequential `if` joins never grow the Rust stack.
    pub(super) fn fir_seq(&mut self, seq: &[&[MirStmt]], mut env: Env, tail: &Tail<'_>) -> Result<FirExpr, FirError> {
        let mut b = Builder::default();
        let mut seq: Vec<&[MirStmt]> = seq.to_vec();
        loop {
            let Some(pos) = seq.iter().position(|blk| !blk.is_empty()) else {
                let end = match tail {
                    Tail::Ret if self.spec.mir.function(&self.fn_name).is_some_and(|f| f.ret == MirType::Unit) => {
                        self.fir_ret(FirExpr::Lit(FirLit::Unit), &env)?
                    }
                    Tail::Ret => return Err(internal(&self.fn_name, "control falls off the end of a non-`Unit` body")),
                    Tail::Join(names) => self.fir_join_value(names, &env)?,
                    Tail::Step(names) => FirExpr::Prim { op: FirPrim::LoopNext, args: vec![self.fir_join_value(names, &env)?] },
                };
                return Ok(b.wrap(end));
            };
            let (stmt, rest_block) = seq[pos].split_first().ok_or_else(|| internal(&self.fn_name, "empty block"))?;
            let mut rest: Vec<&[MirStmt]> = Vec::with_capacity(seq.len() - pos);
            rest.push(rest_block);
            rest.extend_from_slice(&seq[pos + 1..]);
            if let Some(done) = self.fir_stmt(stmt, &rest, &mut b, &mut env, tail)? {
                return Ok(b.wrap(done));
            }
            seq = rest;
        }
    }

    fn fir_join_value(&self, names: &[String], env: &Env) -> Result<FirExpr, FirError> {
        let mut values = Vec::new();
        for n in names {
            let (var, _) = env.get(n).ok_or_else(|| internal(&self.fn_name, format!("local `{n}` is not assigned on every path")))?;
            values.push(FirExpr::Var(*var));
        }
        Ok(fir_pack(values))
    }

    // @sace-calls fir_arm_patterns
    // @sace-calls push_let
    // @sace-calls site_addr
    // @sace-calls ty
    // @sace-calls fir_lower_expr
    // @sace-calls fir_assign_place
    // @sace-calls fir_branches
    // @sace-calls fir_for
    // @sace-calls fir_ret
    // @sace-calls fresh
    // @sace-calls fir_check
    // @sace-calls fir_read_place
    // @sace-calls fir_drop
    // @sace-calls from_u8
    // @sace-calls site_kind
    /// One statement: its bindings and checks go to `b` and `env`; `None` continues with `rest`
    /// (the caller loops), `Some` is the whole remainder (an exit, or branches that continue
    /// with `rest` themselves).
    fn fir_stmt(&mut self, stmt: &MirStmt, rest: &[&[MirStmt]], b: &mut Builder, env: &mut Env, tail: &Tail<'_>) -> Result<Option<FirExpr>, FirError> {
        match stmt {
            MirStmt::Let { name, ty, value } => {
                if name.starts_with("$view")
                    && let crate::mir::MirExprKind::View { op: crate::mir::ViewOp::AsSlice, args } = &value.kind
                    && let Some(crate::mir::MirExpr { kind: crate::mir::MirExprKind::Local(owner), .. }) = args.first()
                {
                    self.views.insert(name.clone(), owner.clone());
                }
                let v = self.fir_lower_expr(value, b, env)?;
                let bind = self.fresh(self.ty(ty)?, name);
                env.insert(name.clone(), (bind.var, bind.ty.clone()));
                b.push_let(vec![bind], v);
            }
            MirStmt::Assign { place, value } => {
                let v = self.fir_lower_expr(value, b, env)?;
                self.fir_assign_place(place, v, b, env)?;
            }
            MirStmt::Expr(e) => {
                let v = self.fir_lower_expr(e, b, env)?;
                b.push_let(Vec::new(), v);
            }
            MirStmt::Return(value) => {
                let v = match value {
                    Some(e) => self.fir_lower_expr(e, b, env)?,
                    None => FirExpr::Lit(FirLit::Unit),
                };
                let result = self.fir_ret(v, env)?;
                return match tail {
                    Tail::Ret => Ok(Some(result)),
                    Tail::Step(_) => Ok(Some(FirExpr::Prim { op: FirPrim::LoopReturn, args: vec![result] })),
                    Tail::Join(_) => Err(unsupported(&self.fn_name, "return inside a state join")),
                };
            }
            MirStmt::TrapIf { cond, code } => {
                let c = self.fir_lower_expr(cond, b, env)?;
                let not_c = FirExpr::Prim { op: FirPrim::Not, args: vec![c] };
                self.fir_check(b, site_addr(stmt), TrapCode::from_u8(*code).map_or(SiteKind::Runtime, TrapCode::site_kind), 0, not_c)?;
            }
            MirStmt::If { cond, then_body, else_body } => {
                let c = self.fir_lower_expr(cond, b, env)?;
                let arms = vec![(FirPattern::Bool(true), then_body.as_slice(), Vec::new()), (FirPattern::Bool(false), else_body.as_slice(), Vec::new())];
                return self.fir_branches(Some(c), None, arms, rest, b, env, tail);
            }
            MirStmt::Match { scrutinee, arms } => {
                let s = self.fir_lower_expr(scrutinee, b, env)?;
                let s = b.atom(self, s, self.ty(&scrutinee.ty)?, "$scrut");
                let arms = self.fir_arm_patterns(&scrutinee.ty, arms)?;
                return self.fir_branches(None, Some(s), arms, rest, b, env, tail);
            }
            MirStmt::ForRange { var, ty, start, end, body } => self.fir_for((var, ty), start, end, body, b, env, tail)?,
            MirStmt::ArraySet { place, index, value } => {
                let i = self.fir_lower_expr(index, b, env)?;
                let i = b.atom(self, i, self.ty(&index.ty)?, "$idx");
                let v = self.fir_lower_expr(value, b, env)?;
                let v = b.atom(self, v, self.ty(&value.ty)?, "$val");
                let arr = self.fir_read_place(place, env)?;
                let (kind, op, ok) = match &place.ty {
                    MirType::Array(_, len) => (SiteKind::ArrayBounds, FirPrim::ArraySet,
                        FirExpr::Prim { op: FirPrim::IndexOk(*len), args: vec![i.clone()] }),
                    MirType::Slice(_) => (SiteKind::SliceBounds, FirPrim::SliceSet,
                        FirExpr::Prim { op: FirPrim::SliceIndexOk, args: vec![arr.clone(), i.clone()] }),
                    _ => return Err(internal(&self.fn_name, "store on a non-array place")),
                };
                self.fir_check(b, site_addr(stmt), kind, 0, ok)?;
                let updated = FirExpr::Prim { op, args: vec![arr, i, v] };
                self.fir_assign_place(place, updated, b, env)?;
            }
            // @sace-calls fir_while
            MirStmt::While { body, .. } => self.fir_while(body, b, env, tail)?,
            MirStmt::Break | MirStmt::Continue => {
                let Tail::Step(names) = tail else { return Err(unsupported(&self.fn_name, "exit outside loop step")) };
                let op = if matches!(stmt, MirStmt::Break) { FirPrim::LoopBreak } else { FirPrim::LoopNext };
                return Ok(Some(FirExpr::Prim { op, args: vec![self.fir_join_value(names, env)?] }));
            }
            // Releasing `Own` boxes is a no-op on erased values; a scrub of `Secret<T>` storage is not.
            MirStmt::Drop(place) => self.fir_drop(place)?,
        }
        Ok(None)
    }
    /// A mutable whole-array view is a borrow, not an independent SSA copy.
    pub(super) fn write_back_view(&mut self, local: &str, updated: FirVar, b: &mut Builder, env: &mut Env) -> Result<(), FirError> {
        let Some(owner) = self.views.get(local).cloned() else { return Ok(()) };
        let Some((_, ty @ FirType::Array(_, len))) = env.get(&owner) else {
            return Err(internal(&self.fn_name, "mutable view owner is not an array"));
        };
        if *len > 4096 {
            return Err(unsupported(&self.fn_name, "large mutable array view write-back"));
        }
        let mut items = Vec::with_capacity(*len);
        for i in 0..*len {
            let idx = FirExpr::Lit(FirLit::Int(i128::from(fir_u32(i)), sal_core::IntWidth::Int64));
            items.push(FirExpr::Prim { op: FirPrim::SliceGet, args: vec![FirExpr::Var(updated), idx] });
        }
        let bind = self.fresh(ty.clone(), &owner);
        env.insert(owner, (bind.var, bind.ty.clone()));
        b.push_let(vec![bind], FirExpr::Array(items));
        Ok(())
    }
}

// @sace-calls fir_collect_types
// @sace-calls fir_fields_of
// @sace-calls fir_check_inductive
/// Every record / choice reachable from the types used by `fns`, converted to `FIR` (cycle-safe).
#[allow(clippy::type_complexity)]
pub(super) fn fir_reachable_types<'f>(
    spec: &SpecModule,
    fns: impl Iterator<Item = &'f FirFn>,
) -> Result<(BTreeMap<String, FirRecord>, BTreeMap<String, FirChoice>), FirError> {
    let mut work: Vec<FirType> = Vec::new();
    for f in fns {
        work.push(f.ret.clone());
        work.extend(f.params.iter().map(|p| p.bind.ty.clone()));
        super::print::fir_collect_types(f, &mut work);
    }
    let mut records = BTreeMap::new();
    let mut choices = BTreeMap::new();
    while let Some(t) = work.pop() {
        match t {
            FirType::Record(n) if !records.contains_key(&n) => {
                let r = spec.mir.records.get(&n).ok_or_else(|| internal("<types>", format!("unknown record `{n}`")))?;
                let fields = super::adt::fir_fields_of(spec, &n, 0, &r.fields)?;
                work.extend(fields.iter().map(|(_, t)| t.clone()));
                records.insert(n.clone(), FirRecord { name: n, fields });
            }
            FirType::Choice(n) if !choices.contains_key(&n) => {
                let c = spec.mir.choices.get(&n).ok_or_else(|| internal("<types>", format!("unknown choice `{n}`")))?;
                let mut variants = Vec::new();
                for (row, v) in c.variants.iter().enumerate() {
                    let fields = super::adt::fir_fields_of(spec, &n, row, &v.fields)?;
                    work.extend(fields.iter().map(|(_, t)| t.clone()));
                    variants.push(FirVariant { name: v.name.clone(), tag: v.tag, fields });
                }
                choices.insert(n.clone(), FirChoice { name: n, variants });
            }
            FirType::Array(e, _) | FirType::Slice(e) | FirType::List(e) => work.push(*e),
            FirType::Tuple(ts) => work.extend(ts),
            _ => {}
        }
    }
    super::adt::fir_check_inductive(&records, &choices)?;
    Ok((records, choices))
}

// @sace-calls fir_reachable_types
// @sace-calls as_fn_shell
/// Attaches to `out` the records / choices each of its functions and laws reaches, checked per
/// item: one that reaches a type `FIR` cannot represent moves to `skipped` on its own, so an
/// unrelated record never poisons the rest of the module.
pub(super) fn fir_partial_types(spec: &SpecModule, out: &mut super::FirModule, skipped: &mut Vec<(String, FirError)>) {
    let mut attach = |f: &FirFn, out: &mut super::FirModule| match fir_reachable_types(spec, std::iter::once(f)) {
        Ok((records, choices)) => {
            out.records.extend(records);
            out.choices.extend(choices);
            true
        }
        Err(e) => {
            skipped.push((f.name.clone(), e));
            false
        }
    };
    for f in std::mem::take(&mut out.functions) {
        if attach(&f, out) {
            out.functions.push(f);
        }
    }
    for l in std::mem::take(&mut out.laws) {
        if attach(&l.as_fn_shell(), out) {
            out.laws.push(l);
        }
    }
}

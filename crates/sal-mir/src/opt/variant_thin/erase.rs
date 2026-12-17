//! Single-variant choice erasure (Wave 4A tag narrowing): an internal choice with exactly one
//! variant ever constructed becomes a tag-free record of that variant's payload, so it stores
//! 0 tag bytes and every `match` on it is its live arm. (Choices of up to 256 variants already
//! store a 1-byte tag, see `crate::mir::layout`.)
//!
//! Fail-closed: a choice is erased only when its every value is built by a variant literal of
//! the module, i.e. no exported function or extern signature, container element, `Own` box,
//! `Slice` view, runtime builtin argument or result or secret scrub reaches it, it owns no `Own`
//! box in any variant (an untyped `Handle` or any
//! secret in the module erases nothing), its surviving variant carries at least one payload
//! field, and no other variant is ever constructed (a `Zero` of any aggregate holding it counts
//! as variant tag 0).

use super::track::{Edits, Tracker, tracked};
use super::{live_arm, vt_ends};
use crate::elide::BodyCert;
use crate::mir::refs::{LocalNames, expr_children, expr_children_mut, for_each_stmt, stmt_parts};
use crate::mir::{MirArg, MirChoiceOrigin, MirExpr, MirExprKind, MirFunction, MirLinkage, MirModule, MirPattern, MirPlace, MirRecord, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Erased choice name → (its record's name, its surviving tag).
type Erasure = BTreeMap<String, (String, i64)>;

// @sace-calls erasable
// @sace-calls vt_subst
// @sace-calls tracked
// @sace-calls erase_fn
// @sace-calls layout_module
/// Erase every erasable choice of `mir` (re-anchoring `certs`), returning their names.
pub(super) fn erase_choices(mir: &mut MirModule, certs: &mut BTreeMap<String, BodyCert>) -> Result<Vec<String>, String> {
    let mut er = Erasure::new();
    for (c, t) in erasable(mir) {
        let rec = format!("{c}$only");
        if !mir.records.contains_key(&rec) {
            er.insert(c, (rec, t));
        }
    }
    if er.is_empty() {
        return Ok(Vec::new());
    }
    for (c, (rec, t)) in &er {
        let choice = mir.choices.remove(c).ok_or_else(|| format!("choice `{c}` vanished"))?;
        let v = choice.variants.into_iter().find(|v| v.tag == *t).ok_or_else(|| format!("choice `{c}` has no tag {t}"))?;
        mir.records.insert(rec.clone(), MirRecord { name: rec.clone(), fields: v.fields, size: 0, align: 0 });
    }
    let fields = mir.records.values_mut().flat_map(|r| r.fields.iter_mut()).chain(mir.choices.values_mut().flat_map(|c| c.variants.iter_mut().flat_map(|v| v.fields.iter_mut())));
    for f in fields {
        vt_subst(&er, &mut f.ty);
    }
    for t in mir.units.values_mut().chain(mir.externs.iter_mut().flat_map(|x| x.params.iter_mut().map(|p| &mut p.ty).chain(std::iter::once(&mut x.ret)))) {
        vt_subst(&er, t);
    }
    let mut fns = std::mem::take(&mut mir.functions);
    for f in &mut fns {
        tracked(f, certs, |f, tr| erase_fn(f, &er, tr))?;
    }
    mir.functions = fns;
    crate::mir::layout::layout_module(mir).map_err(|e| e.to_string())?;
    Ok(er.into_keys().collect())
}

/// Replace every erased choice inside `ty` by its record; `true` when anything changed.
fn vt_subst(er: &Erasure, ty: &mut MirType) -> bool {
    match ty {
        MirType::Choice(c) => match er.get(c) {
            Some((rec, _)) => {
                *ty = MirType::Record(rec.clone());
                true
            }
            None => false,
        },
        MirType::Array(e, _) | MirType::Own(e) | MirType::Slice(e) => vt_subst(er, e),
        MirType::Container(_, args) => args.iter_mut().fold(false, |any, a| vt_subst(er, a) | any),
        _ => false,
    }
}

/// Types, values and roots [`erasable`] collects in one walk of the module.
#[derive(Default)]
struct Scan {
    /// Types whose every reachable choice is pinned.
    roots: Vec<MirType>,
    /// Types of `Zero` values (every reachable choice survives with tag 0).
    zeros: Vec<MirType>,
    survivors: BTreeMap<String, BTreeSet<i64>>,
    /// An untyped runtime `Handle` was seen.
    handle: bool,
}

impl Scan {
    fn scan_ty(&mut self, ty: &MirType) {
        match ty {
            MirType::Container(_, args) => args.iter().for_each(|a| {
                self.roots.push(a.clone());
                self.scan_ty(a);
            }),
            MirType::Own(e) | MirType::Slice(e) => {
                self.roots.push((**e).clone());
                self.scan_ty(e);
            }
            MirType::Array(e, _) => self.scan_ty(e),
            MirType::Handle => self.handle = true,
            _ => {}
        }
    }

    // @sace-calls scan_ty
    fn scan_expr(&mut self, e: &MirExpr) {
        self.scan_ty(&e.ty);
        match &e.kind {
            MirExprKind::Variant { choice, tag, .. } => {
                self.survivors.entry(choice.clone()).or_default().insert(*tag);
            }
            MirExprKind::Zero => self.zeros.push(e.ty.clone()),
            MirExprKind::Runtime { args, .. } => self.roots.extend(std::iter::once(e.ty.clone()).chain(args.iter().map(|a| a.ty.clone()))),
            MirExprKind::Call { args, .. } => args.iter().for_each(|a| if let MirArg::Place(p) = a { self.scan_ty(&p.ty) }),
            _ => {}
        }
        expr_children(e).into_iter().for_each(|c| self.scan_expr(c));
    }

    // @sace-calls scan_ty
    // @sace-calls scan_expr
    fn scan_stmt(&mut self, s: &MirStmt) {
        match s {
            MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. } => self.scan_ty(ty),
            MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => self.scan_ty(&place.ty),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| if let MirPattern::Variant { bindings, .. } = &a.pattern {
                bindings.iter().for_each(|b| self.scan_ty(&b.ty));
            }),
            _ => {}
        }
        stmt_parts(s).0.into_iter().for_each(|e| self.scan_expr(e));
    }
}

/// Every record / choice `ty` reaches by value or through a box, view or container.
fn vt_reach(m: &MirModule, ty: &MirType, out: &mut BTreeSet<String>) {
    match ty {
        MirType::Record(n) => {
            if out.insert(n.clone()) && let Some(r) = m.records.get(n) {
                r.fields.iter().for_each(|f| vt_reach(m, &f.ty, out));
            }
        }
        MirType::Choice(n) => {
            if out.insert(n.clone()) && let Some(c) = m.choices.get(n) {
                c.variants.iter().flat_map(|v| &v.fields).for_each(|f| vt_reach(m, &f.ty, out));
            }
        }
        MirType::Array(e, _) | MirType::Own(e) | MirType::Slice(e) => vt_reach(m, e, out),
        MirType::Container(_, args) => args.iter().for_each(|a| vt_reach(m, a, out)),
        _ => {}
    }
}

// @sace-calls scan_stmt
// @sace-calls scan_ty
// @sace-calls vt_reach
/// Every erasable choice of `m` (see the module docs) and its one surviving tag.
fn erasable(m: &MirModule) -> BTreeMap<String, i64> {
    if !m.scrubs.fns.is_empty() || !m.scrubs.fields.is_empty() {
        return BTreeMap::new();
    }
    let mut scan = Scan::default();
    for f in &m.functions {
        if f.linkage == MirLinkage::Export {
            scan.roots.extend(f.params.iter().map(|p| p.ty.clone()).chain(std::iter::once(f.ret.clone())));
        }
        f.params.iter().for_each(|p| scan.scan_ty(&p.ty));
        scan.scan_ty(&f.ret);
        for_each_stmt(&f.body, &mut |s| scan.scan_stmt(s));
    }
    for x in &m.externs {
        scan.roots.extend(x.params.iter().map(|p| p.ty.clone()).chain(std::iter::once(x.ret.clone())));
    }
    for f in m.records.values().flat_map(|r| &r.fields).chain(m.choices.values().flat_map(|c| c.variants.iter().flat_map(|v| &v.fields))) {
        scan.scan_ty(&f.ty);
    }
    if scan.handle {
        return BTreeMap::new();
    }
    let mut pinned = BTreeSet::new();
    scan.roots.iter().for_each(|t| vt_reach(m, t, &mut pinned));
    let mut zeroed = BTreeSet::new();
    scan.zeros.iter().for_each(|t| vt_reach(m, t, &mut zeroed));
    for c in zeroed {
        scan.survivors.entry(c).or_default().insert(0);
    }
    // A choice owning `Own` boxes (even in a never-built variant) keeps its drop glue untouched.
    m.choices.iter().filter(|(n, c)| c.origin != MirChoiceOrigin::ClosureFamily && !pinned.contains(*n) && !m.needs_drop(&MirType::Choice((*n).clone()))).filter_map(|(n, c)| {
        let tags = scan.survivors.get(n)?;
        let &t = tags.first().filter(|_| tags.len() == 1)?;
        c.variants.iter().any(|v| v.tag == t && !v.fields.is_empty()).then(|| (n.clone(), t))
    }).collect()
}

/// One function being erased.
struct Er<'a> {
    er: &'a Erasure,
    tr: &'a mut Tracker,
    names: LocalNames,
    edits: Edits,
}

// @sace-calls erase_block
// @sace-calls erase_ty
/// Erase every erased choice of `f`: types, variant literals, and `match`es (spliced).
fn erase_fn(f: &mut MirFunction, er: &Erasure, tr: &mut Tracker) -> Result<Edits, String> {
    let mut ctx = Er { er, tr, names: LocalNames::from_fn(f), edits: Edits::default() };
    for p in &mut f.params {
        ctx.erase_ty(&mut p.ty);
    }
    ctx.erase_ty(&mut f.ret);
    ctx.erase_block(&mut f.body)?;
    Ok(ctx.edits)
}

impl Er<'_> {
    // @sace-calls vt_subst
    fn erase_ty(&mut self, ty: &mut MirType) {
        self.edits.changed |= vt_subst(self.er, ty);
    }

    // @sace-calls erase_ty
    fn erase_place(&mut self, p: &mut MirPlace) {
        self.erase_ty(&mut p.ty);
    }

    // @sace-calls erase_ty
    // @sace-calls erase_place
    /// Types and variant literals of `e` and its children.
    fn erase_expr(&mut self, e: &mut MirExpr) {
        if let MirExprKind::Call { args, .. } = &mut e.kind {
            args.iter_mut().for_each(|a| if let MirArg::Place(p) = a { self.erase_place(p) });
        }
        for c in expr_children_mut(e) {
            self.erase_expr(c);
        }
        self.erase_ty(&mut e.ty);
        if let MirExprKind::Variant { choice, fields, .. } = &mut e.kind
            && let Some((rec, _)) = self.er.get(choice)
        {
            e.kind = MirExprKind::Record { name: rec.clone(), fields: std::mem::take(fields) };
            self.edits.changed = true;
        }
    }

    // @sace-calls erase_stmt
    // @sace-calls vt_ends
    // @sace-calls erase_splice
    /// Erase `body` in place, splicing the live arm of each `match` on an erased choice.
    fn erase_block(&mut self, body: &mut Vec<MirStmt>) -> Result<(), String> {
        let mut plans: Vec<Option<(Option<usize>, String)>> = Vec::with_capacity(body.len());
        let mut cut = body.len();
        for (i, stmt) in body.iter_mut().enumerate() {
            let plan = self.erase_stmt(stmt)?;
            let ends = match (&plan, &*stmt) {
                (Some((Some(k), _)), MirStmt::Match { arms, .. }) => arms.get(*k).is_some_and(|a| vt_ends(&a.body, "")),
                _ => false,
            };
            plans.push(plan);
            if ends {
                cut = i + 1;
                break;
            }
        }
        if cut < body.len() {
            self.tr.delete_stmts(body.get(cut..).unwrap_or_default());
            self.edits.changed = true;
        }
        if plans.iter().all(Option::is_none) {
            body.truncate(cut);
            return Ok(());
        }
        let old = std::mem::take(body);
        for (stmt, plan) in old.into_iter().zip(plans) {
            match plan {
                None => body.push(stmt),
                Some((arm, rec)) => {
                    let spliced = self.erase_splice(stmt, arm, &rec)?;
                    body.extend(spliced);
                }
            }
        }
        Ok(())
    }

    // @sace-calls erase_expr
    // @sace-calls erase_ty
    // @sace-calls erase_place
    // @sace-calls erase_block
    /// Erase one statement in place; `Some((live arm, record))` for a `match` to splice.
    fn erase_stmt(&mut self, s: &mut MirStmt) -> Result<Option<(Option<usize>, String)>, String> {
        match s {
            MirStmt::Match { scrutinee, arms } => {
                let erased = match &scrutinee.ty {
                    MirType::Choice(c) => self.er.get(c).cloned(),
                    _ => None,
                };
                let live = erased.as_ref().and_then(|(_, t)| live_arm(arms, *t));
                for (j, a) in arms.iter_mut().enumerate() {
                    if erased.is_some() && Some(j) != live {
                        self.tr.delete_stmts(&a.body);
                        continue;
                    }
                    if let MirPattern::Variant { bindings, .. } = &mut a.pattern {
                        bindings.iter_mut().for_each(|b| self.erase_ty(&mut b.ty));
                    }
                    self.erase_block(&mut a.body)?;
                }
                self.erase_expr(scrutinee);
                return Ok(erased.map(|(rec, _)| {
                    self.edits.changed = true;
                    (live, rec)
                }));
            }
            MirStmt::Let { ty, value, .. } => {
                self.erase_ty(ty);
                self.erase_expr(value);
            }
            MirStmt::Assign { place, value } => {
                self.erase_place(place);
                self.erase_expr(value);
            }
            MirStmt::ArraySet { place, index, value } => {
                self.erase_place(place);
                self.erase_expr(index);
                self.erase_expr(value);
            }
            MirStmt::Drop(place) => self.erase_place(place),
            MirStmt::TrapIf { cond: e, .. } | MirStmt::Expr(e) | MirStmt::Return(Some(e)) => self.erase_expr(e),
            MirStmt::If { cond, then_body, else_body } => {
                self.erase_expr(cond);
                self.erase_block(then_body)?;
                self.erase_block(else_body)?;
            }
            MirStmt::While { cond, body } => {
                self.erase_expr(cond);
                self.erase_block(body)?;
            }
            MirStmt::ForRange { ty, start, end, body, .. } => {
                self.erase_ty(ty);
                self.erase_expr(start);
                self.erase_expr(end);
                self.erase_block(body)?;
            }
            MirStmt::Return(None) | MirStmt::Break | MirStmt::Continue => {}
        }
        Ok(None)
    }

    /// A `match` on an erased choice: its live arm's bindings read the record's fields (from the
    /// scrutinee local, or a fresh one holding it), then the arm's body.
    fn erase_splice(&mut self, stmt: MirStmt, arm: Option<usize>, rec: &str) -> Result<Vec<MirStmt>, String> {
        let MirStmt::Match { scrutinee, mut arms } = stmt else { return Err("erased statement is not a `match`".to_string()) };
        let kept = arm.filter(|&k| k < arms.len()).map(|k| arms.swap_remove(k));
        let bindings = match kept.as_ref().map(|a| &a.pattern) {
            Some(MirPattern::Variant { bindings, .. }) => bindings.clone(),
            _ => Vec::new(),
        };
        let mut out = Vec::new();
        let base = if matches!(scrutinee.kind, MirExprKind::Local(_)) {
            scrutinee
        } else {
            let tmp = self.names.fresh("$vthin.e");
            let ty = MirType::Record(rec.to_string());
            out.push(MirStmt::Let { name: tmp.clone(), ty: ty.clone(), value: scrutinee });
            MirExpr::new(ty, MirExprKind::Local(tmp))
        };
        for b in bindings {
            let value = MirExpr::new(b.ty.clone(), MirExprKind::Field { base: Box::new(base.clone()), field: b.field });
            out.push(MirStmt::Let { name: b.local, ty: b.ty, value });
        }
        if let Some(a) = kept {
            out.extend(a.body);
        }
        Ok(out)
    }
}

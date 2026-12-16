//! Module-level pass that closes the `Secret<T>` temporary gap (Stress P0-09): every compiler
//! `$` temporary of a function whose value holds secret storage, whatever lowering step made it
//! (`$t` / `$rep` / `$row` / `$view_array` / `$rd` / `$al` spills, `$cf` payload bindings, ...),
//! is qualified in [`super::ScrubTable::fns`] and released by a scrub `Drop` on every exit of
//! its block: the block's end, `break` / `continue` out of it, and every `return` (a returned
//! temporary is kept; the backend zeroes it after the copy, see [`super::return_scrub`]).
//! Temporaries lowering already drops, and `Own` holders (moved or released by ownership), are
//! left alone. `verify_secret_exits` then checks every such temporary like a named binding.

use super::{SecretQual, mir_expr_qual, scrub_plan};
use crate::mir::refs::{LocalNames, MatchEnds, block_terminates, expr_children, for_each_stmt, park_return_local};
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirModule, MirPattern, MirPlace, MirStmt, MirType};
use std::collections::{BTreeMap, BTreeSet};

/// Type of local `name` of `f`: a parameter, `let`, `for` variable or `match` payload binding.
pub(super) fn local_type(f: &MirFunction, name: &str) -> Option<MirType> {
    let mut found = f.params.iter().find(|p| p.name == name).map(|p| p.ty.clone());
    for_each_stmt(&f.body, &mut |s| match s {
        MirStmt::Let { name: n, ty, .. } | MirStmt::ForRange { var: n, ty, .. } if n == name => found = Some(ty.clone()),
        MirStmt::Match { arms, .. } => {
            for a in arms {
                if let MirPattern::Variant { bindings, .. } = &a.pattern {
                    found = bindings.iter().find(|b| b.local == name).map(|b| b.ty.clone()).or(found.take());
                }
            }
        }
        _ => {}
    });
    found
}

/// Every `$` local of `f` (`let` or payload binding) that holds secret storage, is no `Own`
/// holder and is never dropped, with the qualifiers its values carry (recorded first).
fn candidates(mir: &MirModule, f: &MirFunction) -> BTreeMap<String, (MirType, SecretQual)> {
    let mut decls: BTreeMap<String, (MirType, SecretQual)> = BTreeMap::new();
    let mut dropped = BTreeSet::new();
    let note = |decls: &mut BTreeMap<String, (MirType, SecretQual)>, name: &str, ty: &MirType, qual: SecretQual| {
        let entry = decls.entry(name.to_string()).or_insert_with(|| (ty.clone(), SecretQual::Plain));
        if !entry.1.has_secret() {
            entry.1 = qual;
        }
    };
    for_each_stmt(&f.body, &mut |s| match s {
        MirStmt::Let { name, ty, value } if name.starts_with('$') => note(&mut decls, name, ty, mir_expr_qual(mir, &f.name, value)),
        MirStmt::Assign { place, value } if place.fields.is_empty() && decls.contains_key(&place.local) => {
            note(&mut decls, &place.local, &place.ty, mir_expr_qual(mir, &f.name, value));
        }
        MirStmt::Drop(p) if p.fields.is_empty() => {
            dropped.insert(p.local.clone());
        }
        MirStmt::Match { scrutinee, arms } => {
            for a in arms {
                let MirPattern::Variant { tag, bindings, .. } = &a.pattern else { continue };
                for b in bindings.iter().filter(|b| b.local.starts_with('$')) {
                    note(&mut decls, &b.local, &b.ty, payload_qual(mir, &scrutinee.ty, *tag, &b.field));
                }
            }
        }
        _ => {}
    });
    decls.retain(|name, (ty, qual)| {
        let recorded = mir.scrubs.place_qual(&f.name, name, &[]);
        if recorded.has_secret() {
            qual.clone_from(recorded);
        }
        !dropped.contains(name) && !mir.needs_drop(ty) && scrub_plan(mir, ty, qual).is_some()
    });
    decls
}

/// Qualifiers of payload field `field` of variant `tag` of the choice type `ty`.
fn payload_qual(mir: &MirModule, ty: &MirType, tag: i64, field: &str) -> SecretQual {
    let MirType::Choice(name) = ty else { return SecretQual::Plain };
    let Some((row, v)) = mir.choices.get(name).and_then(|c| c.variants.iter().enumerate().find(|(_, v)| v.tag == tag)) else {
        return SecretQual::Plain;
    };
    let quals = mir.scrubs.fields.get(name).and_then(|rows| rows.get(row));
    v.fields.iter().position(|f| f.name == field).and_then(|i| quals.and_then(|q| q.get(i))).cloned().unwrap_or_default()
}

/// `true` if `e` reads (or edits) one of `names`.
fn mentions(e: &MirExpr, names: &BTreeSet<&str>) -> bool {
    let edits = match &e.kind {
        MirExprKind::Local(n) => names.contains(n.as_str()),
        MirExprKind::Call { args, .. } => args.iter().any(|a| matches!(a, MirArg::Place(p) if names.contains(p.local.as_str()))),
        _ => false,
    };
    edits || expr_children(e).into_iter().any(|c| mentions(c, names))
}

/// Block-structured rewrite inserting the candidates' `Drop`s on every exit.
struct Rewrite<'a> {
    mir: &'a MirModule,
    cands: &'a BTreeMap<String, (MirType, SecretQual)>,
    /// Candidates declared so far in each open block, outermost first.
    frames: Vec<Vec<String>>,
    /// Frame count at the entry of each enclosing loop body.
    loops: Vec<usize>,
    /// Every local name of the function (fresh `$ret.scrub` names avoid them).
    names: LocalNames,
    /// `$ret.scrub` locals parked by this pass (returned values that read a dropped candidate).
    parked: Vec<String>,
}

impl Rewrite<'_> {
    /// `Drop`s, innermost first, of the candidates declared in frames `from..` (except `keep`).
    fn drops(&self, from: usize, keep: Option<&str>) -> Vec<MirStmt> {
        let live = self.frames.iter().skip(from).flatten().rev().filter(|n| keep != Some(n.as_str()));
        live.filter_map(|n| self.cands.get(n).map(|(ty, _)| MirStmt::Drop(MirPlace { local: n.clone(), fields: Vec::new(), ty: ty.clone() })))
            .collect()
    }

    // @sace-calls block_terminates
    fn block(&mut self, stmts: Vec<MirStmt>, seed: Vec<String>) -> Vec<MirStmt> {
        self.frames.push(seed);
        let mut out = Vec::with_capacity(stmts.len());
        for s in stmts {
            self.stmt(s, &mut out);
        }
        if !block_terminates(MatchEnds::Verified(self.mir), &out) {
            out.extend(self.drops(self.frames.len().saturating_sub(1), None));
        }
        self.frames.pop();
        out
    }

    fn stmt(&mut self, s: MirStmt, out: &mut Vec<MirStmt>) {
        match s {
            MirStmt::If { cond, then_body, else_body } => {
                let then_body = self.block(then_body, Vec::new());
                out.push(MirStmt::If { cond, then_body, else_body: self.block(else_body, Vec::new()) });
            }
            MirStmt::While { cond, body } => {
                self.loops.push(self.frames.len());
                out.push(MirStmt::While { cond, body: self.block(body, Vec::new()) });
                self.loops.pop();
            }
            MirStmt::ForRange { var, ty, start, end, body } => {
                self.loops.push(self.frames.len());
                out.push(MirStmt::ForRange { var, ty, start, end, body: self.block(body, Vec::new()) });
                self.loops.pop();
            }
            MirStmt::Match { scrutinee, mut arms } => {
                for arm in &mut arms {
                    let seed = match &arm.pattern {
                        MirPattern::Variant { bindings, .. } => bindings.iter().filter(|b| self.cands.contains_key(&b.local)).map(|b| b.local.clone()).collect(),
                        _ => Vec::new(),
                    };
                    arm.body = self.block(std::mem::take(&mut arm.body), seed);
                }
                out.push(MirStmt::Match { scrutinee, arms });
            }
            MirStmt::Break | MirStmt::Continue => {
                out.extend(self.drops(self.loops.last().copied().unwrap_or(0), None));
                out.push(s);
            }
            MirStmt::Return(value) => self.ret(value, out),
            MirStmt::Let { name, ty, value } => {
                if self.cands.contains_key(&name)
                    && let Some(frame) = self.frames.last_mut()
                {
                    frame.push(name.clone());
                }
                out.push(MirStmt::Let { name, ty, value });
            }
            other => out.push(other),
        }
    }

    /// `return [value]`: drop every live candidate first; a returned candidate is kept, and a
    /// value reading a dropped candidate is parked in a fresh `$ret.scrub` local before the drops.
    // @sace-calls park_return_local
    fn ret(&mut self, value: Option<MirExpr>, out: &mut Vec<MirStmt>) {
        let live: BTreeSet<&str> = self.frames.iter().flatten().map(String::as_str).collect();
        let keep = match &value {
            Some(MirExpr { kind: MirExprKind::Local(n), .. }) if live.contains(n.as_str()) => Some(n.clone()),
            _ => None,
        };
        let value = match value {
            Some(v) if keep.is_none() && mentions(&v, &live) => {
                let (name, expr) = park_return_local(&mut self.names, "$ret.scrub", v, out);
                self.parked.push(name);
                Some(expr)
            }
            other => other,
        };
        out.extend(self.drops(0, keep.as_deref()));
        out.push(MirStmt::Return(value));
    }
}

/// Qualify and scrub every secret `$` temporary of every function of `mir` (see the module docs).
// @sace-calls from_fn
// @sace-calls register_ret_temps
pub(in crate::mir) fn scrub_temps(mir: &mut MirModule) {
    if mir.scrubs.fields.is_empty() && mir.scrubs.fns.is_empty() {
        return;
    }
    let mut updates = Vec::new();
    for (i, f) in mir.functions.iter().enumerate() {
        let cands = candidates(mir, f);
        if cands.is_empty() {
            continue;
        }
        let mut rw = Rewrite { mir, cands: &cands, frames: Vec::new(), loops: Vec::new(), names: LocalNames::from_fn(f), parked: Vec::new() };
        let body = rw.block(f.body.clone(), Vec::new());
        let quals: Vec<(String, SecretQual)> = cands.iter().map(|(n, (_, q))| (n.clone(), q.clone())).collect();
        updates.push((i, body, quals, rw.parked));
    }
    for (i, body, quals, parked) in updates {
        let Some(f) = mir.functions.get_mut(i) else { continue };
        f.body = body;
        let fn_name = f.name.clone();
        mir.scrubs.register_ret_temps(&fn_name, parked);
        let places = &mut mir.scrubs.fns.entry(fn_name).or_default().places;
        for (name, qual) in quals.into_iter().filter(|(_, q)| q.has_secret()) {
            places.entry(name).or_default().insert(Vec::new(), qual);
        }
    }
}

//! What integer narrowing may touch, and every write to it.
//!
//! A *key* is a function-internal local (by name: shadowing declarations share one key) or a
//! field of a record. A key is tracked only when every value it can ever hold is written by
//! `SAL-MIR` this pass sees:
//!
//! * a local qualifies when every declaration (`let`, `for`) has the same 64-bit integer type,
//!   it is no parameter and no `match` binding, its address never escapes (an `edit` argument or
//!   a `Drop`) and it holds no secret; a compiler temporary (`$...`, such as the `$br` result of
//!   an `if` expression) is *frozen*: its range is solved, so values flowing through it can still
//!   narrow, but the temporary itself keeps its type;
//! * a record field qualifies when its record never crosses a boundary whose layout someone
//!   else fixes ([`excluded_records`]) and no `edit` argument addresses the field itself.
//!
//! A field also holds the all-zero value of a `Zero` aggregate, so its range always holds `0`.

use super::facts::requires_prefix;
use super::iv::wide_source;
use crate::mir::refs::expr_children;
use crate::mir::secret_scrub::SecretQual;
use crate::mir::{MirArg, MirExpr, MirExprKind, MirFunction, MirLinkage, MirModule, MirPlace, MirStmt, MirType};
use sal_core::numeric::IntWidth;
use std::collections::{BTreeMap, BTreeSet};

/// A narrowable storage location.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Key {
    /// Local `name` of function number `fn`.
    Local(usize, String),
    /// Field `field` of record `record`.
    Field(String, String),
}

/// Where a written value comes from.
#[derive(Debug, Clone, Copy)]
pub(super) enum Src<'m> {
    /// The value of an expression of function number `fn`.
    Expr(usize, &'m MirExpr),
    /// A `for` induction variable over `start..end` of function number `fn`; `true` when the
    /// loop has a [`crate::mir::for_head`] (range invariants), which also reads the variable at
    /// `i == start` on an empty range and at `i == end` on exit.
    Range(usize, &'m MirExpr, &'m MirExpr, bool),
}

/// Declared type of every local of one function (`None`: two declarations disagree).
pub(super) type LocalTypes = BTreeMap<String, Option<MirType>>;

/// Per-function declaration facts gathered in one walk.
#[derive(Debug, Default)]
struct FnDecls {
    types: LocalTypes,
    /// Locals that can never be tracked.
    poisoned: BTreeSet<String>,
    /// Locals declared by `let` / `for` / a `match` binding.
    declared: BTreeSet<String>,
}

/// Keys whose address escapes: exact keys, and field names a place could not resolve.
#[derive(Debug, Default)]
pub(super) struct Poison {
    pub keys: BTreeSet<Key>,
    pub field_names: BTreeSet<String>,
}

/// Everything [`collect`] found.
#[derive(Debug, Default)]
pub(super) struct Decls<'m> {
    /// Tracked keys and their declared 64-bit width.
    pub widths: BTreeMap<Key, IntWidth>,
    pub writes: Vec<(Key, Src<'m>)>,
    /// Bare locals (tracked or not) some `assign` or `edit` argument writes, and parameters a
    /// body declaration shadows.
    pub assigned: BTreeSet<Key>,
    /// Tracked keys whose range is solved but which never narrow (compiler temporaries).
    pub frozen: BTreeSet<Key>,
    pub local_types: Vec<LocalTypes>,
    /// Field types of every record.
    pub rec_fields: BTreeMap<String, BTreeMap<String, MirType>>,
}

/// The record field `place` writes, when its path resolves through `types` (`Err(field)`: it
/// does not resolve, so every field of that name is suspect; `Ok(None)`: no record field).
pub(super) fn place_field(place: &MirPlace, types: &LocalTypes, rec_fields: &BTreeMap<String, BTreeMap<String, MirType>>) -> Result<Option<(String, String)>, String> {
    let Some(last) = place.fields.last() else { return Ok(None) };
    let mut ty = types.get(&place.local).cloned().flatten().ok_or_else(|| last.clone())?;
    let mut owner = None;
    for f in &place.fields {
        let MirType::Record(r) = &ty else { return Err(last.clone()) };
        let next = rec_fields.get(r).and_then(|fs| fs.get(f)).cloned().ok_or_else(|| last.clone())?;
        owner = Some((r.clone(), f.clone()));
        ty = next;
    }
    Ok(owner)
}

/// Declares `name: ty` in `d`, poisoning conflicting declarations.
fn declare(d: &mut FnDecls, name: &str, ty: &MirType) {
    let slot = d.types.entry(name.to_string()).or_insert_with(|| Some(ty.clone()));
    if slot.as_ref() != Some(ty) {
        *slot = None;
    }
}

// @sace-calls declare
/// Declarations, bindings and escaping places of `body`.
fn scan_decls(body: &[MirStmt], d: &mut FnDecls) {
    for stmt in body {
        match stmt {
            MirStmt::Let { name, ty, .. } => {
                declare(d, name, ty);
                d.declared.insert(name.clone());
            }
            MirStmt::ForRange { var, ty, body, .. } => {
                declare(d, var, ty);
                d.declared.insert(var.clone());
                scan_decls(body, d);
            }
            MirStmt::If { then_body, else_body, .. } => {
                scan_decls(then_body, d);
                scan_decls(else_body, d);
            }
            MirStmt::While { body, .. } => scan_decls(body, d),
            MirStmt::Match { arms, .. } => {
                for arm in arms {
                    if let crate::mir::MirPattern::Variant { bindings, .. } = &arm.pattern {
                        for b in bindings {
                            declare(d, &b.local, &b.ty);
                            d.poisoned.insert(b.local.clone());
                            d.declared.insert(b.local.clone());
                        }
                    }
                    scan_decls(&arm.body, d);
                }
            }
            MirStmt::Drop(place) | MirStmt::ArraySet { place, .. } => {
                d.poisoned.insert(place.local.clone());
            }
            _ => {}
        }
    }
}

/// Records and choices a type walk has reached; `choices` stops recursive choices (a `Tree`
/// whose node holds `Own<Tree>`), `records` stops recursive records.
#[derive(Default)]
struct Reach {
    records: BTreeSet<String>,
    choices: BTreeSet<String>,
}

/// Every type `ty` holds inline or behind a wrapper, recursing into records and choices.
fn records_in(ty: &MirType, m: &MirModule, out: &mut Reach) {
    match ty {
        MirType::Record(r) => {
            if out.records.insert(r.clone()) {
                for f in m.records.get(r).map(|r| r.fields.as_slice()).unwrap_or_default() {
                    records_in(&f.ty, m, out);
                }
            }
        }
        MirType::Choice(c) if out.choices.insert(c.clone()) => {
            for v in m.choices.get(c).map(|c| c.variants.as_slice()).unwrap_or_default() {
                for f in &v.fields {
                    records_in(&f.ty, m, out);
                }
            }
        }
        MirType::Array(inner, _) | MirType::Own(inner) | MirType::Slice(inner) => records_in(inner, m, out),
        MirType::Container(_, args) => args.iter().for_each(|a| records_in(a, m, out)),
        _ => {}
    }
}

/// Records `ty` holds behind an `Own` box, a runtime container or a `Slice` view.
fn opaque_records(ty: &MirType, m: &MirModule, out: &mut Reach) {
    match ty {
        MirType::Own(inner) | MirType::Slice(inner) => records_in(inner, m, out),
        MirType::Container(_, args) => args.iter().for_each(|a| records_in(a, m, out)),
        MirType::Array(inner, _) => opaque_records(inner, m, out),
        _ => {}
    }
}

// @sace-calls opaque_records
// @sace-calls records_in
fn exclude_expr(e: &MirExpr, m: &MirModule, out: &mut Reach) {
    opaque_records(&e.ty, m, out);
    if let MirExprKind::Runtime { args, .. } = &e.kind {
        records_in(&e.ty, m, out);
        for a in args {
            records_in(&a.ty, m, out);
        }
    }
    if let MirExprKind::Call { args, .. } = &e.kind {
        for a in args {
            if let MirArg::Place(p) = a {
                opaque_records(&p.ty, m, out);
            }
        }
    }
    for c in expr_children(e) {
        exclude_expr(c, m, out);
    }
}

// @sace-calls exclude_expr
// @sace-calls opaque_records
fn exclude_stmts(body: &[MirStmt], m: &MirModule, out: &mut Reach) {
    for stmt in body {
        crate::mir::refs::for_each_stmt(std::slice::from_ref(stmt), &mut |s| {
            match s {
                MirStmt::Let { ty, .. } | MirStmt::ForRange { ty, .. } => opaque_records(ty, m, out),
                MirStmt::Assign { place, .. } | MirStmt::ArraySet { place, .. } | MirStmt::Drop(place) => opaque_records(&place.ty, m, out),
                _ => {}
            }
            crate::mir::refs::stmt_parts(s).0.into_iter().for_each(|e| exclude_expr(e, m, out));
        });
    }
}

// @sace-calls records_in
/// Every record `e` (or a sub-expression, or an `edit` place) mentions.
fn mentioned_records(e: &MirExpr, m: &MirModule, out: &mut Reach) {
    records_in(&e.ty, m, out);
    if let MirExprKind::Call { args, .. } = &e.kind {
        for a in args {
            if let MirArg::Place(p) = a {
                records_in(&p.ty, m, out);
            }
        }
    }
    for c in expr_children(e) {
        mentioned_records(c, m, out);
    }
}

// @sace-calls requires_prefix
// @sace-calls records_in
// @sace-calls mentioned_records
/// Records the leading `requires` prefix of `f` mentions: a check there runs *before* the later
/// `requires` that bound the parameters hold, so nothing it touches may rely on those bounds.
fn prefix_records(f: &MirFunction, m: &MirModule, out: &mut Reach) {
    for stmt in f.body.iter().take(requires_prefix(&f.body)) {
        if let MirStmt::Let { ty, .. } = stmt {
            records_in(ty, m, out);
        }
        crate::mir::refs::stmt_parts(stmt).0.into_iter().for_each(|e| mentioned_records(e, m, out));
    }
}

// @sace-calls records_in
/// Records a secret local, parameter or result of `f` holds (`Secret<Rec>` is a plain record in
/// `SAL-MIR`): their scrub drops address the record's original fields.
fn secret_records(f: &MirFunction, m: &MirModule, out: &mut Reach) {
    let Some(s) = m.scrubs.fns.get(&f.name) else { return };
    if s.ret != SecretQual::Plain {
        records_in(&f.ret, m, out);
    }
    let secret = |n: &str| s.places.contains_key(n);
    f.params.iter().filter(|p| secret(&p.name)).for_each(|p| records_in(&p.ty, m, out));
    crate::mir::refs::for_each_stmt(&f.body, &mut |st| match st {
        MirStmt::Let { name, ty, .. } | MirStmt::ForRange { var: name, ty, .. } if secret(name) => records_in(ty, m, out),
        MirStmt::Match { arms, .. } => {
            for arm in arms {
                if let crate::mir::MirPattern::Variant { bindings, .. } = &arm.pattern {
                    bindings.iter().filter(|b| secret(&b.local)).for_each(|b| records_in(&b.ty, m, out));
                }
            }
        }
        _ => {}
    });
}

// @sace-calls records_in
// @sace-calls opaque_records
// @sace-calls exclude_stmts
// @sace-calls prefix_records
// @sace-calls secret_records
/// Records whose layout narrowing must keep: those an exported function or extern signature,
/// a choice payload, an `Own` box, a runtime container, a `Slice`, a `sal_rt_*` call, a secret
/// scrub (a secret field, local, parameter or result) or a leading `requires` check reaches, and
/// every record nested inside one of them.
pub(super) fn excluded_records(m: &MirModule) -> BTreeSet<String> {
    let mut out = Reach::default();
    for r in m.scrubs.fields.keys() {
        records_in(&MirType::Record(r.clone()), m, &mut out);
    }
    for f in m.functions.iter().filter(|f| f.linkage == MirLinkage::Export) {
        f.params.iter().for_each(|p| records_in(&p.ty, m, &mut out));
        records_in(&f.ret, m, &mut out);
    }
    for x in &m.externs {
        x.params.iter().for_each(|p| records_in(&p.ty, m, &mut out));
        records_in(&x.ret, m, &mut out);
    }
    for c in m.choices.values() {
        c.variants.iter().flat_map(|v| &v.fields).for_each(|f| records_in(&f.ty, m, &mut out));
    }
    for r in m.records.values() {
        r.fields.iter().for_each(|f| opaque_records(&f.ty, m, &mut out));
    }
    for f in &m.functions {
        f.params.iter().for_each(|p| opaque_records(&p.ty, m, &mut out));
        opaque_records(&f.ret, m, &mut out);
        exclude_stmts(&f.body, m, &mut out);
        prefix_records(f, m, &mut out);
        secret_records(f, m, &mut out);
    }
    out.records
}

// @sace-calls scan_decls
// @sace-calls declare
/// Declaration facts of `f`.
fn fn_decls(f: &MirFunction, m: &MirModule) -> FnDecls {
    let mut d = FnDecls::default();
    for p in &f.params {
        declare(&mut d, &p.name, &p.ty);
        d.poisoned.insert(p.name.clone());
    }
    scan_decls(&f.body, &mut d);
    if let Some(secrets) = m.scrubs.fns.get(&f.name) {
        d.poisoned.extend(secrets.places.keys().cloned());
    }
    d
}

// @sace-calls wide_source
/// `true` when `ty` is a 64-bit integer narrowing may rewrite.
pub(super) fn wide_int(ty: &MirType) -> Option<IntWidth> {
    match ty {
        MirType::Int(w) if wide_source(*w) => Some(*w),
        _ => None,
    }
}

// @sace-calls fn_decls
// @sace-calls excluded_records
// @sace-calls wide_int
// @sace-calls collect_writes
/// Tracked keys and every write to them across `m`.
pub(super) fn collect(m: &MirModule) -> Decls<'_> {
    let mut out = Decls::default();
    let excluded = excluded_records(m);
    out.rec_fields = m.records.iter().map(|(n, r)| (n.clone(), r.fields.iter().map(|f| (f.name.clone(), f.ty.clone())).collect())).collect();
    for r in m.records.values().filter(|r| !excluded.contains(&r.name)) {
        for f in &r.fields {
            if let Some(w) = wide_int(&f.ty) {
                out.widths.insert(Key::Field(r.name.clone(), f.name.clone()), w);
            }
        }
    }
    let mut poison = Poison::default();
    for (fi, f) in m.functions.iter().enumerate() {
        let d = fn_decls(f, m);
        // A parameter a body declaration shadows reads as that local afterwards: never bound it.
        for p in f.params.iter().filter(|p| d.declared.contains(&p.name)) {
            out.assigned.insert(Key::Local(fi, p.name.clone()));
        }
        for name in d.declared.iter().filter(|n| !d.poisoned.contains(*n)) {
            if let Some(w) = d.types.get(name).cloned().flatten().as_ref().and_then(wide_int) {
                out.widths.insert(Key::Local(fi, name.clone()), w);
                if name.starts_with('$') {
                    out.frozen.insert(Key::Local(fi, name.clone()));
                }
            }
        }
        out.local_types.push(d.types);
        super::writes::collect_writes(fi, &f.body, &mut out, &mut poison);
    }
    // An escaping local or field address (an `edit` argument) poisons the key.
    out.widths.retain(|k, _| !poison.keys.contains(k) && !matches!(k, Key::Field(_, f) if poison.field_names.contains(f)));
    out.writes.retain(|(k, _)| out.widths.contains_key(k));
    out
}

//! Certified contract elision: drop runtime `requires` / `ensures` checks whose obligations a
//! prover discharged ([`ProvedFacts`] from `sal prove --emit-facts`).
//!
//! Elision rewrites the checked module before `SAL-MIR` lowering, so the backend never emits
//! the clause's `TRAP_CONTRACT` branch. It is fail-closed:
//!
//! * the facts of a function count only when the `FIR` hash recomputed from the module being
//!   compiled equals the recorded one (any edit to the function or a transitive callee makes
//!   its facts stale);
//! * `ensures` clause `i` of `f` is dropped only when every site of the clause (its own
//!   well-definedness and its truth) is proved;
//! * `requires` clause `i` of `f` is dropped only for an internal function (not an export,
//!   so `--entry` must be given; exports are resolved by the backend's own
//!   [`EntryExports`], so a mangled `sal_ns_...` entry spelling exports too), when every function of the module lowered to `FIR` with
//!   current facts and every call site's `requires i of f` site, plus the clause's own
//!   well-definedness, is proved;
//! * only `Certified` facts (Lean kernel, Tier 0) are used unless `allow_smt`
//!   (`--elide=smt`) also admits `SmtChecked` ones. Generic functions are never touched.
//!
//! [`elide_proved`] also returns the certified *body* sites of every current, non-generic
//! function left with no runtime `ensures`, and the functions whose `requires` still checked
//! at runtime may be skipped per call site: when `--entry` resolves, every such clause's own
//! well-definedness is `Certified`, and the facts are current, a call site certifying every
//! kept clause calls a `requires`-free internal clone instead (see [`super::elide_body`]).

use sal_core::ast::{ContractClause, Expr, Item, Module, Stmt};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::mir::EntryExports;
use sal_mir::fir::{FirFn, ObligationSite, SiteKind, SitePart, lower_spec_to_fir_partial};
use sal_mir::spec::lower_module_to_spec_mir;
use super::elide_body::{BodyCert, body_cert};
use std::collections::{BTreeMap, BTreeSet};

/// What [`elide_proved_contracts`] did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ElisionReport {
    /// `"<fn> requires|ensures <i>"` for every dropped clause.
    pub elided: Vec<String>,
    /// Why facts were ignored (stale hashes, missing functions).
    pub notes: Vec<String>,
}

/// `true` when every site of `f` selected by `pick` is proved at an admitted trust.
fn elide_all_proved(f: &FirFn, facts: &FnFacts, allow_smt: bool, pick: &dyn Fn(&ObligationSite) -> bool) -> bool {
    let ok = |t: &FactTrust| *t == FactTrust::Certified || (allow_smt && *t == FactTrust::SmtChecked);
    f.sites.iter().filter(|s| pick(s)).all(|s| facts.elide_sites.get(&s.id).is_some_and(ok))
}

// @sace-calls elide_all_proved
// @sace-calls fn_is_internal
/// The clauses to drop, as `(function, is_requires, clause index)`.
fn elide_plan(fir: &sal_mir::fir::FirModule, valid: &BTreeMap<String, &FnFacts>, whole: bool, exports: Option<&EntryExports>, allow_smt: bool) -> BTreeSet<(String, bool, u32)> {
    let mut out = BTreeSet::new();
    for f in &fir.functions {
        let Some(facts) = valid.get(&f.name) else { continue };
        for c in &f.ensures {
            if elide_all_proved(f, facts, allow_smt, &|s| s.part == SitePart::Ensures(c.index)) {
                out.insert((f.name.clone(), false, c.index));
            }
        }
        let internal = exports.is_some_and(|e| e.fn_is_internal(&f.name));
        if !(whole && internal) {
            continue;
        }
        for c in &f.requires {
            let own = elide_all_proved(f, facts, allow_smt, &|s| s.part == SitePart::Requires(c.index));
            let target = Some((f.name.clone(), c.index));
            let callers = fir.functions.iter().all(|g| valid.get(&g.name).is_some_and(|gf| elide_all_proved(g, gf, allow_smt, &|s| s.kind == SiteKind::Requires && s.callee == target)));
            if own && callers {
                out.insert((f.name.clone(), true, c.index));
            }
        }
    }
    out
}

// @sace-calls elide_proved
/// `module` with every contract clause `facts` prove dropped (see the module docs).
/// `entries` are the exported roots (`None`: every function is exported).
#[must_use]
pub fn elide_proved_contracts(module: &Module, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> (Module, ElisionReport) {
    let el = elide_proved(module, sal_core::TargetId::Native, facts, entries, allow_smt);
    (el.module, el.report)
}

/// What [`elide_proved`] found.
#[derive(Debug, Clone)]
pub(crate) struct Elided {
    /// The module with every fully proved clause dropped.
    pub module: Module,
    pub report: ElisionReport,
    /// The body certificate of every function that has one.
    pub certs: BTreeMap<String, BodyCert>,
    /// Functions whose certified call sites may call a `requires`-free clone, with the
    /// `requires` clauses `module` still checks in them.
    pub clones: BTreeMap<String, BTreeSet<u32>>,
    /// `module` with every `requires` of the [`Self::clones`] functions dropped: the bodies of
    /// the clones (`None` when there are none).
    pub unchecked: Option<Module>,
}

// @sace-calls lower_module_to_spec_mir
// @sace-calls lower_spec_to_fir_partial
// @sace-calls fir_fn_hash
// @sace-calls elide_plan
// @sace-calls from_entries
// @sace-calls body_cert
// @sace-calls elide_all_proved
// @sace-calls without_requires
/// [`elide_proved_contracts`], plus body certificates and `requires`-free clone candidates.
pub(crate) fn elide_proved(module: &Module, target: sal_core::TargetId, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> Elided {
    let resolved = sal_core::resolve_module_for_target_cow(module, target);
    let module = resolved.as_ref();
    let mut report = ElisionReport::default();
    let spec = match lower_module_to_spec_mir(module, entries) {
        Ok(s) => s,
        Err(e) => {
            report.notes.push(format!("no elision: {e}"));
            return Elided { module: module.clone(), report, certs: BTreeMap::new(), clones: BTreeMap::new(), unchecked: None };
        }
    };
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    let mut valid = BTreeMap::new();
    for f in &fir.functions {
        let direct = facts.functions.get(&f.name);
        if let Some(ff) = direct
            && ff.fir_hash == fir_fn_hash(&fir, f)
        {
            valid.insert(f.name.clone(), ff);
            continue;
        }
        let target_name = sal_core::target_override_spec_name(&f.name, target);
        if let Some(ff) = facts.functions.get(&target_name) {
            let mut target_fn = f.clone();
            target_fn.name.clone_from(&target_name);
            if ff.fir_hash == fir_fn_hash(&fir, &target_fn) {
                valid.insert(f.name.clone(), ff);
                continue;
            }
        }
        if direct.is_some() || facts.functions.contains_key(&target_name) {
            report.notes.push(format!("`{}`: FIR hash mismatch (stale facts), nothing elided", f.name));
        }
    }
    let whole = skipped.is_empty() && fir.functions.iter().all(|f| valid.contains_key(&f.name));
    // Same resolver as the backend's `internal` linkage; an unresolved entry elides no `requires`.
    let exports = entries.map(|e| EntryExports::from_entries(e, spec.mir.functions.iter().map(|f| f.name.as_str())));
    if let Some(x) = exports.as_ref().filter(|x| !x.unresolved.is_empty()) {
        report.notes.push(format!("`--entry` {:?} names no function: no `requires` check elided", x.unresolved));
    }
    let plan = elide_plan(&fir, &valid, whole, exports.as_ref(), allow_smt);
    let resolved = exports.as_ref().is_some_and(|x| x.unresolved.is_empty());
    let mut out = module.clone();
    let (mut certs, mut clones) = (BTreeMap::new(), BTreeMap::new());
    for item in &mut out.items {
        let Item::Fn(decl) = item else { continue };
        if !decl.sig.type_params.is_empty() {
            continue;
        }
        let name = sal_core::qualify_idempotent(&decl.sig.namespace, &decl.sig.name);
        let (mut req, mut ens) = (0u32, 0u32);
        let (mut kept_requires, mut kept_ensures) = (Vec::new(), Vec::new());
        decl.contracts.retain(|c| {
            let (is_req, i) = match c {
                ContractClause::Requires(..) => (true, &mut req),
                ContractClause::Ensures(..) => (false, &mut ens),
            };
            let drop = plan.contains(&(name.clone(), is_req, *i));
            if drop {
                report.elided.push(format!("{name} {} {i}", if is_req { "requires" } else { "ensures" }));
            } else if is_req {
                kept_requires.push(*i);
            } else {
                kept_ensures.push(*i);
            }
            *i += 1;
            !drop
        });
        let Some((f, ff)) = fir.functions.iter().find(|f| f.name == name).zip(valid.get(&name)) else { continue };
        // Kept `ensures` with `old(...)` inject entry snapshots before the body, so skip those.
        // @sace-calls ensures_has_old
        if (kept_ensures.is_empty() || !ensures_has_old(&decl.contracts))
            && let Some(cert) = body_cert(f, ff, &kept_requires, &kept_ensures)
        {
            certs.insert(name.clone(), cert);
        }
        // A clone may skip clause `i` only where its truth is certified, so its own
        // well-definedness must be certified too (it would otherwise trap on entry).
        if resolved && !kept_requires.is_empty() && kept_requires.iter().all(|&i| elide_all_proved(f, ff, false, &|s| s.part == SitePart::Requires(i))) {
            clones.insert(name, kept_requires.into_iter().collect());
        }
    }
    let unchecked = (!clones.is_empty()).then(|| without_requires(&out, &clones));
    Elided { module: out, report, certs, clones, unchecked }
}

/// `module` with every `requires` clause of the functions named in `clones` dropped.
fn without_requires(module: &Module, clones: &BTreeMap<String, BTreeSet<u32>>) -> Module {
    let mut out = module.clone();
    for item in &mut out.items {
        if let Item::Fn(decl) = item
            && clones.contains_key(&sal_core::qualify_idempotent(&decl.sig.namespace, &decl.sig.name))
        {
            decl.contracts.retain(|c| !matches!(c, ContractClause::Requires(..)));
        }
    }
    out
}

// @sace-calls expr_has_old
/// `true` if any remaining `ensures` clause contains `old(...)` (which injects entry snapshots).
fn ensures_has_old(contracts: &[ContractClause]) -> bool {
    contracts.iter().any(|c| matches!(c, ContractClause::Ensures(e, _) if expr_has_old(e)))
}

// @sace-calls expr_has_old
fn stmts_have_old(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|s| match s {
        Stmt::Let { value, .. } | Stmt::Expr { expr: value, .. } => expr_has_old(value),
        Stmt::Assign { target, value, .. } => expr_has_old(target) || expr_has_old(value),
        Stmt::If { cond, then_body, else_body, .. } => expr_has_old(cond) || stmts_have_old(then_body) || stmts_have_old(else_body),
        Stmt::While { cond, body, .. } => expr_has_old(cond) || stmts_have_old(body),
        Stmt::ForRange { start, end, body, .. } => expr_has_old(start) || expr_has_old(end) || stmts_have_old(body),
        Stmt::ForEach { iter, body, .. } => expr_has_old(iter) || stmts_have_old(body),
        Stmt::Match { scrutinee, arms, .. } => expr_has_old(scrutinee) || arms.iter().any(|a| stmts_have_old(&a.body)),
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_has_old),
        Stmt::Defer { body, .. } => stmts_have_old(body),
        Stmt::Break(_) | Stmt::Continue(_) => false,
    })
}

// @sace-calls stmts_have_old
fn expr_has_old(expr: &Expr) -> bool {
    match expr {
        Expr::Old { .. } => true,
        Expr::UnitWrap { expr: e, .. }
        | Expr::Cast { expr: e, .. }
        | Expr::Unary { expr: e, .. }
        | Expr::FieldAccess { base: e, .. }
        | Expr::Try { expr: e, .. } => expr_has_old(e),
        Expr::Binary { lhs, rhs, .. } => expr_has_old(lhs) || expr_has_old(rhs),
        Expr::Call { args, .. } => args.iter().any(|a| expr_has_old(&a.expr)),
        Expr::MethodCall { receiver, args, .. } | Expr::CallExpr { callee: receiver, args, .. } => {
            expr_has_old(receiver) || args.iter().any(|a| expr_has_old(&a.expr))
        }
        Expr::If { cond, then_body, else_body, .. } => expr_has_old(cond) || stmts_have_old(then_body) || stmts_have_old(else_body),
        Expr::Match { scrutinee, arms, .. } => expr_has_old(scrutinee) || arms.iter().any(|a| stmts_have_old(&a.body)),
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_has_old),
        _ => false,
    }
}

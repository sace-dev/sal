//! Contract-clause elision: which `requires` / `ensures` clauses the current facts prove, the
//! module with them dropped, and the body certificates / clone candidates of what remains
//! (see the [`super`] docs for the fail-closed rules).

use super::body::body_cert;
use super::{ElisionReport, Elided};
use crate::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use crate::fir::{FirFn, FirModule, ObligationSite, SiteKind, SitePart, lower_spec_to_fir_partial};
use crate::mir::EntryExports;
use crate::spec::lower_module_to_spec_mir;
use sal_core::TargetId;
use sal_core::ast::{ContractClause, Expr, FnDecl, Item, Module, Stmt};
use std::collections::{BTreeMap, BTreeSet};

/// `true` when every site of `f` selected by `pick` is proved at an admitted trust.
fn elide_all_proved(f: &FirFn, facts: &FnFacts, allow_smt: bool, pick: &dyn Fn(&ObligationSite) -> bool) -> bool {
    let ok = |t: &FactTrust| *t == FactTrust::Certified || (allow_smt && *t == FactTrust::SmtChecked);
    f.sites.iter().filter(|s| pick(s)).all(|s| facts.elide_sites.get(&s.id).is_some_and(ok))
}

// @sace-calls elide_all_proved
// @sace-calls fn_is_internal
/// The clauses to drop, as `(function, is_requires, clause index)`.
fn elide_plan(fir: &FirModule, valid: &BTreeMap<String, &FnFacts>, whole: bool, exports: Option<&EntryExports>, allow_smt: bool) -> BTreeSet<(String, bool, u32)> {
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

// @sace-calls fir_fn_hash
// @sace-calls target_override_spec_name
/// The facts of every function of `fir` whose `FIR` hash (or, for a `target(...)` override,
/// the hash under its target-resolved spec name) matches, noting every stale one.
fn current_facts<'f>(fir: &FirModule, facts: &'f ProvedFacts, target: TargetId, report: &mut ElisionReport) -> BTreeMap<String, &'f FnFacts> {
    let mut valid = BTreeMap::new();
    for f in &fir.functions {
        let direct = facts.functions.get(&f.name);
        if let Some(ff) = direct
            && ff.fir_hash == fir_fn_hash(fir, f)
        {
            valid.insert(f.name.clone(), ff);
            continue;
        }
        let target_name = sal_core::target_override_spec_name(&f.name, target);
        if let Some(ff) = facts.functions.get(&target_name) {
            let mut target_fn = f.clone();
            target_fn.name.clone_from(&target_name);
            if ff.fir_hash == fir_fn_hash(fir, &target_fn) {
                valid.insert(f.name.clone(), ff);
                continue;
            }
        }
        if direct.is_some() || facts.functions.contains_key(&target_name) {
            report.notes.push(format!("`{}`: FIR hash mismatch (stale facts), nothing elided", f.name));
        }
    }
    valid
}

// @sace-calls lower_module_to_spec_mir
// @sace-calls lower_spec_to_fir_partial
// @sace-calls current_facts
// @sace-calls elide_plan
// @sace-calls from_entries
// @sace-calls body_cert
// @sace-calls elide_all_proved
// @sace-calls without_requires
// @sace-calls ensures_has_old
// @sace-calls proved_variant
/// `module` resolved for `target` with every clause `facts` prove dropped, plus body
/// certificates, `requires`-free clone candidates, current and `requires`-bearing functions.
#[must_use]
pub fn elide_proved_for_target(module: &Module, target: TargetId, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> Elided {
    let resolved = sal_core::resolve_module_for_target_cow(module, target);
    let module = resolved.as_ref();
    let mut report = ElisionReport::default();
    let spec = match lower_module_to_spec_mir(module, entries) {
        Ok(s) => s,
        Err(e) => {
            report.notes.push(format!("no elision: {e}"));
            return Elided { module: module.clone(), report, certs: BTreeMap::new(), clones: BTreeMap::new(), unchecked: None, current: BTreeSet::new(), assumes: BTreeSet::new(), variants: BTreeMap::new(), thin: None };
        }
    };
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    let valid = current_facts(&fir, facts, target, &mut report);
    let whole = skipped.is_empty() && fir.functions.iter().all(|f| valid.contains_key(&f.name));
    // Same resolver as the backend's `internal` linkage; an unresolved entry elides no `requires`.
    let exports = entries.map(|e| EntryExports::from_entries(e, spec.mir.functions.iter().map(|f| f.name.as_str())));
    if let Some(x) = exports.as_ref().filter(|x| !x.unresolved.is_empty()) {
        report.notes.push(format!("`--entry` {:?} names no function: no `requires` check elided", x.unresolved));
    }
    let plan = elide_plan(&fir, &valid, whole, exports.as_ref(), allow_smt);
    // Variant facts trust only certified proofs, of the `ensures` and of every dropped `requires`.
    let strict = if allow_smt { elide_plan(&fir, &valid, whole, exports.as_ref(), false) } else { plan.clone() };
    let resolved = exports.as_ref().is_some_and(|x| x.unresolved.is_empty());
    let mut out = module.clone();
    let (mut certs, mut clones, mut assumes, mut variants) = (BTreeMap::new(), BTreeMap::new(), BTreeSet::new(), BTreeMap::new());
    for item in &mut out.items {
        let Item::Fn(decl) = item else { continue };
        if !decl.sig.type_params.is_empty() {
            continue;
        }
        let name = sal_core::qualify_idempotent(&decl.sig.namespace, &decl.sig.name);
        if decl.contracts.iter().any(|c| matches!(c, ContractClause::Requires(..))) {
            assumes.insert(name.clone());
        }
        if let Some(v) = proved_variant(module, decl, &name, &plan, &strict) {
            variants.insert(name.clone(), v);
        }
        let (mut req, mut ens) = (0u32, 0u32);
        let (mut kept_requires, mut kept_ensures) = (Vec::new(), Vec::new());
        decl.contracts.retain(|c| {
            let (is_req, i) = match c {
                ContractClause::Requires(..) => (true, &mut req),
                ContractClause::Ensures(..) => (false, &mut ens),
                ContractClause::Decreases(..) => return true,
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
    assumes.extend(fir.functions.iter().filter(|f| !f.requires.is_empty()).map(|f| f.name.clone()));
    let unchecked = (!clones.is_empty()).then(|| without_requires(&out, &clones));
    let current = valid.into_keys().collect();
    Elided { module: out, report, certs, clones, unchecked, current, assumes, variants, thin: None }
}

// @sace-calls ensures_variant
/// The variant an `ensures isOk(result)` / `isSome(result)` clause of `name` proves, when that
/// clause is dropped on certified facts alone (`strict`) and so is every `requires` of `name`
/// that `plan` drops (its proof holds under them); never when a user function, extern or
/// parameter of `decl` may shadow the built-in test ([`crate::opt::ensures_variant`]).
fn proved_variant(module: &Module, decl: &FnDecl, name: &str, plan: &BTreeSet<(String, bool, u32)>, strict: &BTreeSet<(String, bool, u32)>) -> Option<crate::opt::ProvedVariant> {
    if plan.iter().any(|k| k.0 == name && k.1 && !strict.contains(k)) {
        return None;
    }
    let ensures = decl.contracts.iter().filter_map(|c| match c {
        ContractClause::Ensures(e, _) => Some(e),
        ContractClause::Requires(..) | ContractClause::Decreases(..) => None,
    });
    let mut proved = ensures.zip(0u32..).filter(|(_, i)| strict.contains(&(name.to_string(), false, *i)));
    proved.find_map(|(e, _)| crate::opt::ensures_variant(e, module, decl))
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
        Stmt::If { cond, then_body, else_body, .. } | Stmt::IfLet { scrutinee: cond, then_body, else_body, .. } => expr_has_old(cond) || stmts_have_old(then_body) || stmts_have_old(else_body),
        Stmt::While { cond, body, .. } => expr_has_old(cond) || stmts_have_old(body),
        Stmt::ForRange { start, end, body, .. } => expr_has_old(start) || expr_has_old(end) || stmts_have_old(body),
        Stmt::ForEach { iter, body, .. } => expr_has_old(iter) || stmts_have_old(body),
        Stmt::Match { scrutinee, arms, .. } => expr_has_old(scrutinee) || arms.iter().any(|a| stmts_have_old(&a.body)),
        Stmt::Return { value, .. } => value.as_ref().is_some_and(expr_has_old),
        Stmt::Defer { body, .. } | Stmt::Unsafe { body, .. } => stmts_have_old(body),
        Stmt::Fiber(fiber) => fiber.arms.iter().any(|a| a.args.iter().any(|arg| expr_has_old(&arg.expr)) || stmts_have_old(&a.body)),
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
        Expr::If { cond, then_body, else_body, .. } | Expr::IfLet { scrutinee: cond, then_body, else_body, .. } => expr_has_old(cond) || stmts_have_old(then_body) || stmts_have_old(else_body),
        Expr::Match { scrutinee, arms, .. } => expr_has_old(scrutinee) || arms.iter().any(|a| stmts_have_old(&a.body)),
        Expr::ArrayLit { elements, .. } => elements.iter().any(expr_has_old),
        _ => false,
    }
}

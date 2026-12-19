//! Diagnostic-only SAL source spans of `FIR` obligation sites (see [`crate::spec_spans`]).
//!
//! [`fir_attach_site_spans`] numbers every function and law of a lowered `FIR` module again,
//! exactly as lowering numbered it, and gives each [`ObligationSite`] the span of the source
//! statement its anchor node was lowered from: an `ensures` obligation the span of its clause,
//! a check inside a clause the clause's span, and a body check the span of its statement (else
//! the function's declaration). Nothing here changes a site's identity: `span` is neither
//! printed nor hashed, and site equality ignores it.

use super::lower::fir_number_sites;
use super::{FirModule, ObligationSite, SitePart};
use crate::mir::MirFunction;
use crate::mir::sites::{SiteNode, SiteNumbering, site_addr};
use crate::spec::{MirLaw, SpecModule};
use crate::spec_spans::SpecSpans;
use sal_core::ast::Span;
use std::collections::BTreeMap;

// @sace-calls fir_number_sites
// @sace-calls site_law_numbering
// @sace-calls site_attach
// @sace-calls clause_span
/// Attaches the SAL source span of every site of `fir` (lowered from `spec`) recorded in
/// `spans`; a site with no recorded span keeps `None`.
pub fn fir_attach_site_spans(spec: &SpecModule, spans: &SpecSpans, fir: &mut FirModule) {
    let preds = |list: Option<&Vec<String>>| -> Vec<&MirFunction> { list.into_iter().flatten().filter_map(|p| spec.mir.function(p)).collect() };
    for f in &mut fir.functions {
        let Ok(n) = fir_number_sites(spec, &f.name) else { continue };
        let contract = spec.contract(&f.name);
        let mut fns = preds(contract.map(|c| &c.requires));
        fns.extend(spec.mir.function(&f.name));
        fns.extend(preds(contract.map(|c| &c.ensures)));
        let name = f.name.clone();
        site_attach(&n, &fns, spans, &|part| spans.clause_span(spec, &name, part), &mut f.sites);
    }
    for law in &mut fir.laws {
        let Some(mir_law) = spec.laws.iter().find(|l| l.name == law.name) else { continue };
        let Some(n) = site_law_numbering(spec, mir_law) else { continue };
        let fns: Vec<&MirFunction> = preds(Some(&mir_law.requires)).into_iter().chain(preds(Some(&mir_law.ensures))).collect();
        let name = law.name.clone();
        site_attach(&n, &fns, spans, &|part| spans.clause_span(spec, &name, part), &mut law.sites);
    }
}

// @sace-calls walk_fn
// @sace-calls ensures_site
/// The site numbering `FIR` lowering gives `law` (its `requires`, then its `ensures` clauses).
fn site_law_numbering(spec: &SpecModule, law: &MirLaw) -> Option<SiteNumbering> {
    let requires_of = |callee: &str| spec.requires_count(callee);
    let mut n = SiteNumbering::default();
    for (i, p) in law.requires.iter().enumerate() {
        n.walk_fn(spec.mir.function(p)?, SitePart::Requires(u32::try_from(i).ok()?), &requires_of);
    }
    for (i, p) in law.ensures.iter().enumerate() {
        let (f, clause) = (spec.mir.function(p)?, u32::try_from(i).ok()?);
        n.walk_fn(f, SitePart::Ensures(clause), &requires_of);
        n.ensures_site(site_addr(f), clause);
    }
    Some(n)
}

/// The span of every node of `f`: the function itself (its declaration), each statement and
/// every expression inside it (the statement's span, else the declaration).
fn site_node_spans(f: &MirFunction, spans: &SpecSpans, out: &mut BTreeMap<SiteNode, Span>) {
    let decl = spans.decl(&f.name);
    if let Some(d) = decl {
        out.insert(SiteNode { addr: site_addr(f), stmt: false }, d);
    }
    let stmts = spans.stmts.get(&f.name);
    let mut index = 0usize;
    crate::mir::refs::for_each_stmt(&f.body, &mut |stmt| {
        let span = stmts.and_then(|s| s.get(index).copied().flatten()).or(decl);
        index += 1;
        let Some(span) = span else { return };
        out.insert(SiteNode { addr: site_addr(stmt), stmt: true }, span);
        let mut todo = crate::mir::refs::stmt_parts(stmt).0;
        while let Some(e) = todo.pop() {
            out.entry(SiteNode { addr: site_addr(e), stmt: false }).or_insert(span);
            todo.extend(crate::mir::refs::expr_children(e));
        }
    });
}

// @sace-calls site_node_spans
/// Sets the span of each of `sites` from numbering `n` over the bodies `fns` (`clause`: the
/// fallback span of a site part).
fn site_attach(n: &SiteNumbering, fns: &[&MirFunction], spans: &SpecSpans, clause: &dyn Fn(SitePart) -> Option<Span>, sites: &mut [ObligationSite]) {
    let mut at = BTreeMap::new();
    for f in fns {
        site_node_spans(f, spans, &mut at);
    }
    for (numbered, node) in n.sites.iter().zip(&n.nodes) {
        let Some(site) = usize::try_from(numbered.id.0).ok().and_then(|i| sites.get_mut(i)) else { continue };
        if site.id == numbered.id && site.kind == numbered.kind {
            site.span = at.get(node).copied().or_else(|| clause(numbered.part));
        }
    }
}

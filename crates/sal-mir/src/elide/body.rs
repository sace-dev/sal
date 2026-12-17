//! Certified body-check elision: drop the runtime check of an arithmetic, cast, shift, rotate
//! or bounds site of a function body whose obligation the prover discharged, and send a call
//! whose callee `requires` are certified at that very site to a `requires`-free clone.
//!
//! Facts name sites by their spec numbering (the function's own `requires` clauses, its
//! contract-free body, then its `ensures` clauses). A backend emits *executable* `SAL-MIR`,
//! where every contract clause still checked at runtime is inlined. A certificate is matched to
//! executable MIR exactly, never by kind alone:
//!
//! * only a function with no `ensures` left at runtime qualifies (its executable body then
//!   lowers exactly like the spec body; `ensures` checks would interleave with returns);
//! * its executable sites must be, in order, the sites of every `requires` clause still
//!   checked (each followed by its `Contract` trap) and then the spec body sites, with equal
//!   kinds (and, for a callee `requires` site, equal callee and clause) at every position and
//!   equal counts; anything else elides nothing in the function;
//! * a site is elided only when its fact is [`FactTrust::Certified`] (Lean kernel or Tier 0,
//!   never SMT-only), the function's `FIR` hash matches (checked by the caller), and its kind
//!   is one a backend can drop ([`elidable`]).
//!
//! The function's own `requires` still hold on entry: every clause is either checked by that
//! verified prefix or was dropped only because every call site proves it.
//!
//! **Per-call-site `requires`.** A callee `f` that keeps `requires` checks (some call site is
//! unproved) gets an internal clone `f$proved` with no `requires` ([`link_proved`]) when every
//! kept clause's own well-definedness is certified. An aligned call node of `f` whose
//! `requires i of f` site is certified for every kept clause `i` calls the clone; every other
//! call keeps calling the checked `f`. The clone's body certificate is `f`'s without its prefix
//! (its body proofs assume the `requires` that its callers now certify).

use super::{Elided, ProofLink};
use crate::facts::{FactTrust, FnFacts};
use crate::fir::{FirFn, ObligationSite, SiteKind, SitePart};
use crate::mir::{MirError, MirFnOrigin, MirFunction, MirLinkage, MirModule, MirStmt, SiteNode, lower_module_to_mir, obligation_site_nodes, redirect_calls};
use sal_core::ast::Module;
use std::collections::{BTreeMap, BTreeSet};

/// Executable-MIR nodes whose check is certified, with the certified kind.
pub type ProvedNodes = BTreeMap<(SiteNode, SiteKind), FactTrust>;

/// A site as alignment compares it: its kind and, for a callee `requires`, callee and clause.
type SiteSig = (SiteKind, Option<(String, u32)>);

/// The certified body sites of one function, in its spec numbering.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct BodyCert {
    /// Expected executable sites before the body: each `requires` clause still checked.
    prefix: Vec<SiteSig>,
    /// Spec body sites in order.
    body: Vec<SiteSig>,
    /// Expected executable sites after a single terminal `Return`: each kept `ensures` clause.
    tail: Vec<SiteSig>,
    /// `requires` clauses of each callee, to number executable call sites like the spec does.
    requires_of: BTreeMap<String, u32>,
    /// Positions in `body` of the certified elidable sites.
    proved: BTreeSet<usize>,
    /// Subset of certified casts also proved to fit `UInt8`.
    bytes: BTreeSet<usize>,
    /// Positions in `body` of the certified callee `requires` sites.
    calls: BTreeSet<usize>,
}

/// How a backend lowers the `requires`-free module its `f$proved` clones are cut from.
pub trait CloneLowering {
    /// `module` lowered for `entries` exactly like the backend lowered the module it emits,
    /// before any backend-specific step.
    ///
    /// # Errors
    ///
    /// Returns [`MirError`] if lowering fails.
    fn lower_free(&mut self, module: &Module, entries: Option<&[&str]>) -> Result<MirModule, MirError>;

    /// Called once per clone added from the last [`Self::lower_free`] result (for example to
    /// carry debug spans from `original` to `clone`).
    fn adopt_clone(&mut self, _original: &str, _clone: &str) {}
}

/// Plain [`lower_module_to_mir`] clone lowering (no debug spans).
#[derive(Debug, Clone, Copy, Default)]
pub struct PlainLowering;

impl CloneLowering for PlainLowering {
    // @sace-calls lower_module_to_mir
    fn lower_free(&mut self, module: &Module, entries: Option<&[&str]>) -> Result<MirModule, MirError> {
        lower_module_to_mir(module, entries)
    }
}

/// Site kinds whose runtime check a backend can drop.
const fn elidable(kind: SiteKind) -> bool {
    matches!(
        kind,
        SiteKind::Contract
            | SiteKind::AddOverflow
            | SiteKind::SubOverflow
            | SiteKind::MulOverflow
            | SiteKind::DivZero
            | SiteKind::DivOverflow
            | SiteKind::RemZero
            | SiteKind::RemOverflow
            | SiteKind::NegOverflow
            | SiteKind::CastOverflow
            | SiteKind::ShiftCount
            | SiteKind::RotateCount
            | SiteKind::ArrayBounds
            | SiteKind::SliceBounds
    )
}

fn sig(s: &ObligationSite) -> SiteSig {
    (s.kind, s.callee.clone())
}

impl BodyCert {
    /// The `requires` clauses of `callee` the spec numbering counts at each of its call sites.
    pub(crate) fn requires_count(&self, callee: &str) -> u32 {
        self.requires_of.get(callee).copied().unwrap_or(0)
    }

    // @sace-calls sig
    /// `true` when `sites` (a function's executable sites, numbered with [`Self::requires_count`])
    /// align with this certificate exactly.
    pub(crate) fn aligned(&self, sites: &[(ObligationSite, SiteNode)]) -> bool {
        sites.len() == self.prefix.len() + self.body.len() + self.tail.len()
            && sites.iter().map(|s| sig(&s.0)).eq(self.prefix.iter().chain(&self.body).chain(&self.tail).cloned())
    }

    // @sace-calls sig
    /// This (aligned) certificate re-anchored on a rewritten function whose executable sites are
    /// `sites`: `map` sends every surviving old executable position to its new one, and a new
    /// position no old one maps to is uncertified. `None` unless every `requires` prefix and
    /// `ensures` tail site keeps its exact place and every survivor keeps its signature.
    pub(crate) fn remap(&self, sites: &[(ObligationSite, SiteNode)], map: &BTreeMap<usize, usize>) -> Option<Self> {
        let (n, t, tail_at) = (self.prefix.len(), self.tail.len(), self.prefix.len() + self.body.len());
        let len = sites.len().checked_sub(n + t)?;
        let old: Vec<&SiteSig> = self.prefix.iter().chain(&self.body).chain(&self.tail).collect();
        for (&o, &p) in map {
            let same = old.get(o).zip(sites.get(p)).is_some_and(|(s, (x, _))| sig(x) == **s);
            let place = if o < n { Some(o) } else if o >= tail_at { (o - tail_at).checked_add(n + len) } else { None };
            if !same || place.is_some_and(|q| q != p) || (place.is_none() && !(n..n + len).contains(&p)) {
                return None;
            }
        }
        if (0..n).chain(tail_at..tail_at + t).any(|o| !map.contains_key(&o)) {
            return None;
        }
        let moved = |k: &usize| map.get(&(k + n)).and_then(|p| p.checked_sub(n));
        Some(Self {
            prefix: self.prefix.clone(),
            body: sites.get(n..n + len)?.iter().map(|(s, _)| sig(s)).collect(),
            tail: self.tail.clone(),
            requires_of: self.requires_of.clone(),
            proved: self.proved.iter().filter_map(moved).collect(),
            bytes: self.bytes.iter().filter_map(moved).collect(),
            calls: self.calls.iter().filter_map(moved).collect(),
        })
    }
}

// @sace-calls elidable
// @sace-calls sig
/// The certificate of `f` (current `facts`) when `kept_requires` clauses are still checked at
/// runtime and no `ensures` is; `None` when it certifies nothing.
pub(super) fn body_cert(f: &FirFn, facts: &FnFacts, kept_requires: &[u32], kept_ensures: &[u32]) -> Option<BodyCert> {
    let part = |p: SitePart| f.sites.iter().filter(move |s| s.part == p);
    let mut prefix = Vec::new();
    for &i in kept_requires {
        prefix.extend(part(SitePart::Requires(i)).map(sig));
        prefix.push((SiteKind::Contract, None));
    }
    let mut tail = Vec::new();
    for &i in kept_ensures {
        tail.extend(part(SitePart::Ensures(i)).filter(|s| s.kind != SiteKind::Ensures).map(sig));
        tail.push((SiteKind::Contract, None));
    }
    let body: Vec<&ObligationSite> = part(SitePart::Body).collect();
    let certified = |s: &ObligationSite| matches!(facts.elide_sites.get(&s.id), Some(FactTrust::Certified | FactTrust::CertifiedByte));
    let pick = |keep: &dyn Fn(SiteKind) -> bool| body.iter().enumerate().filter(|(_, s)| keep(s.kind) && certified(s)).map(|(k, _)| k).collect::<BTreeSet<usize>>();
    let (proved, calls) = (pick(&elidable), pick(&|k| k == SiteKind::Requires));
    let bytes = body.iter().enumerate().filter(|(_, s)| {
        s.kind == SiteKind::CastOverflow && facts.elide_sites.get(&s.id) == Some(&FactTrust::CertifiedByte)
    }).map(|(k, _)| k).collect();
    let mut requires_of = BTreeMap::new();
    for (callee, i) in f.sites.iter().filter_map(|s| s.callee.as_ref()) {
        let n = requires_of.entry(callee.clone()).or_insert(0u32);
        *n = (*n).max(i.saturating_add(1));
    }
    (!proved.is_empty() || !calls.is_empty()).then(|| BodyCert { prefix, body: body.into_iter().map(sig).collect(), tail, requires_of, proved, bytes, calls })
}

/// Number of `MirStmt::Return` nodes anywhere in `stmts`.
fn count_returns(stmts: &[MirStmt]) -> usize {
    stmts.iter().map(|s| match s {
        MirStmt::Return(_) => 1,
        MirStmt::If { then_body, else_body, .. } => count_returns(then_body) + count_returns(else_body),
        MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => count_returns(body),
        MirStmt::Match { arms, .. } => arms.iter().map(|a| count_returns(&a.body)).sum(),
        _ => 0,
    }).sum()
}

/// Name of the internal `requires`-free clone of `f` (`$` never occurs in a SAL name).
#[must_use]
pub fn clone_name(f: &str) -> String {
    format!("{f}$proved")
}

/// Certified nodes, redirected calls (call node address → clone), and one report line per
/// function.
#[derive(Debug, Default)]
struct Matched {
    nodes: ProvedNodes,
    calls: BTreeMap<usize, String>,
    lines: Vec<String>,
}

// @sace-calls obligation_site_nodes
// @sace-calls clone_name
// @sace-calls count_returns
/// Matches every certificate against the executable function of the same name in `fns`
/// (see the module docs), recording certified nodes and calls that may skip their callee's
/// kept `requires` (`clones`: callee → kept clauses).
fn match_certs(fns: &[MirFunction], certs: &BTreeMap<String, BodyCert>, clones: &BTreeMap<String, BTreeSet<u32>>, out: &mut Matched) {
    for f in fns {
        let Some(cert) = certs.get(&f.name) else { continue };
        let sites = obligation_site_nodes(f, &|c| cert.requires_of.get(c).copied().unwrap_or(0));
        let n = cert.prefix.len();
        let single_exit = cert.tail.is_empty()
            || (count_returns(&f.body) == 1 && matches!(f.body.last(), Some(MirStmt::Return(_))));
        let aligned = single_exit
            && sites.len() == n + cert.body.len() + cert.tail.len()
            && sites.iter().map(|s| sig(&s.0)).eq(cert.prefix.iter().chain(&cert.body).chain(&cert.tail).cloned());
        if !aligned {
            out.lines.push(format!("{}: executable sites do not match the proved body, no body check elided", f.name));
            continue;
        }
        let at = |k: usize| sites.get(n + k);
        for &k in &cert.proved {
            if let Some((s, node)) = at(k) {
                let fact = if cert.bytes.contains(&k) { FactTrust::CertifiedByte } else { FactTrust::Certified };
                out.nodes.insert((*node, s.kind), fact);
            }
        }
        let mut certified: BTreeMap<SiteNode, (&str, BTreeSet<u32>)> = BTreeMap::new();
        for (s, node) in cert.calls.iter().filter_map(|&k| at(k)) {
            if let Some((callee, i)) = &s.callee {
                certified.entry(*node).or_insert((callee.as_str(), BTreeSet::new())).1.insert(*i);
            }
        }
        let mut redirected = 0usize;
        for (node, (callee, ok)) in certified {
            if clones.get(callee).is_some_and(|kept| kept.is_subset(&ok)) {
                out.calls.insert(node.addr, clone_name(callee));
                redirected += 1;
            }
        }
        let checks = cert.proved.len();
        match (checks, redirected) {
            (0, 0) => {}
            (_, 0) => out.lines.push(format!("{}: {checks} body check(s)", f.name)),
            _ => out.lines.push(format!("{}: {checks} body check(s), {redirected} call(s) skip proved `requires`", f.name)),
        }
    }
}

// @sace-calls match_certs
// @sace-calls lower_free
// @sace-calls adopt_clone
// @sace-calls redirect_calls
// @sace-calls clone_name
// @sace-calls total_functions
// @sace-calls thin_clone
/// Matches `el`'s certificates against `mir` (the backend's executable `SAL-MIR`, lowered from
/// `el.module` for `entries`), adds the `requires`-free clone of every callee a certified call
/// site now calls (cut from `lowering`'s lowering of [`Elided::unchecked`]), redirects those
/// calls, and computes the proved-total functions of the result.
///
/// Certified nodes are keyed by address: the backend must emit this very `mir` (moving the
/// module is fine, rebuilding or cloning its bodies is not).
///
/// # Errors
///
/// Returns [`MirError`] if lowering the clones' module fails.
pub fn link_proved(mir: &mut MirModule, el: &Elided, entries: Option<&[&str]>, lowering: &mut dyn CloneLowering) -> Result<ProofLink, MirError> {
    let mut m = Matched::default();
    match_certs(&mir.functions, &el.certs, &el.clones, &mut m);
    let wanted: BTreeSet<String> = m.calls.values().cloned().collect();
    if let (false, Some(unchecked)) = (wanted.is_empty(), &el.unchecked) {
        let free = lowering.lower_free(unchecked, entries)?;
        let start = mir.functions.len();
        mir.scrubs.fields.extend(free.scrubs.fields.clone());
        for f in el.clones.keys().filter(|f| wanted.contains(&clone_name(f))) {
            if let Some(body) = free.functions.iter().find(|g| &g.name == f) {
                let origin = MirFnOrigin::ProvedClone { original: f.clone() };
                let mut clone = MirFunction { name: clone_name(f), origin, linkage: MirLinkage::Internal, ..body.clone() };
                // A variant-thinned module gives the clone its original's rewrite, or no clone.
                if el.thin.as_ref().is_some_and(|plan| !plan.thin_clone(mir, f, &mut clone)) {
                    continue;
                }
                mir.functions.push(clone);
                lowering.adopt_clone(f, &clone_name(f));
            }
            if let Some(secrets) = free.scrubs.fns.get(f) {
                mir.scrubs.fns.insert(clone_name(f), secrets.clone());
            }
        }
        let certs = el.certs.iter().filter(|(f, _)| el.clones.contains_key(*f)).map(|(f, c)| (clone_name(f), BodyCert { prefix: Vec::new(), ..c.clone() })).collect();
        match_certs(&mir.functions[start..], &certs, &el.clones, &mut m);
    }
    // Only clones that exist may be called (a clone's own calls may name one nobody else wanted).
    let present: BTreeSet<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    m.calls.retain(|_, c| present.contains(c.as_str()));
    for f in &mut mir.functions {
        redirect_calls(&mut f.body, &m.calls);
    }
    let total = super::total::total_functions(mir, &m.nodes, el);
    Ok(ProofLink { nodes: m.nodes, lines: m.lines, total })
}

// @sace-calls match_certs
/// Certified nodes of function `f` of `mir` for a hand-built certificate (`prefix` / `body`
/// site kinds, certified `proved` body positions): lets backend tests exercise check elision
/// on sites `FIR` cannot prove yet. Not a soundness path.
#[doc(hidden)]
#[must_use]
pub fn certified_nodes_for_test(mir: &MirModule, f: &str, prefix: &[SiteKind], body: &[SiteKind], proved: &[usize]) -> ProvedNodes {
    let sigs = |k: &[SiteKind]| k.iter().map(|&k| (k, None)).collect();
    let cert = BodyCert { prefix: sigs(prefix), body: sigs(body), proved: proved.iter().copied().collect(), ..BodyCert::default() };
    let mut m = Matched::default();
    match_certs(&mir.functions, &BTreeMap::from([(f.to_string(), cert)]), &BTreeMap::new(), &mut m);
    m.nodes
}

#[cfg(test)]
mod elide_body_tests {
    use super::{BodyCert, Matched, SiteKind, match_certs};
    use crate::mir::{MirModule, lower_module_to_mir};
    use std::collections::{BTreeMap, BTreeSet};

    /// `a + b`, then `- c`, behind one exported `requires`.
    const SRC: &str = "function f(a: Int, b: Int, c: Int) returns Int\n  requires a >= c\n  let s = a + b\n  return s - c\nend\n";

    fn mir() -> Result<MirModule, String> {
        let module = sal_core::parse_module(SRC).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        lower_module_to_mir(&module, None).map_err(|e| e.to_string())
    }

    fn cert(prefix: &[SiteKind], body: &[SiteKind], proved: &[usize]) -> BTreeMap<String, BodyCert> {
        let sigs = |k: &[SiteKind]| k.iter().map(|&k| (k, None)).collect();
        let proved = proved.iter().copied().collect::<BTreeSet<_>>();
        let c = BodyCert { prefix: sigs(prefix), body: sigs(body), proved, ..BodyCert::default() };
        BTreeMap::from([("f".to_string(), c)])
    }

    fn matched(mir: &MirModule, certs: &BTreeMap<String, BodyCert>) -> Matched {
        let mut m = Matched::default();
        match_certs(&mir.functions, certs, &BTreeMap::new(), &mut m);
        m
    }

    #[test]
    fn only_an_exactly_aligned_certificate_elides() -> Result<(), String> {
        let mir = mir()?;
        let (add, sub) = (SiteKind::AddOverflow, SiteKind::SubOverflow);
        let m = matched(&mir, &cert(&[SiteKind::Contract], &[add, sub], &[1]));
        assert_eq!(m.nodes.keys().map(|(_, k)| *k).collect::<Vec<_>>(), [sub], "{:?}", m.lines);
        assert_eq!(m.lines, ["f: 1 body check(s)"]);
        // A certificate naming the right position with the wrong kind, a body one site short,
        // a missing `requires` prefix, or an unknown function elides nothing.
        for bad in [cert(&[SiteKind::Contract], &[add, add], &[1]), cert(&[SiteKind::Contract], &[add], &[0]), cert(&[], &[add, sub], &[1])] {
            let m = matched(&mir, &bad);
            assert!(m.nodes.is_empty() && m.lines.iter().all(|l| l.contains("do not match")), "{:?}", m.lines);
        }
        let mut other = cert(&[SiteKind::Contract], &[add, sub], &[1]);
        other.insert("g".to_string(), other.get("f").cloned().unwrap_or_default());
        other.remove("f");
        assert!(matched(&mir, &other).nodes.is_empty());
        Ok(())
    }
}

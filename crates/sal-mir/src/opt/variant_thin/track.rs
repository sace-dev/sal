//! Body-certificate re-anchoring for the rewrites of [`super`].
//!
//! Body certificates are positional: site `k` of a function's executable `SAL-MIR` (the
//! [`obligation_site_nodes`] walk) is certified or not. A rewrite keeps every surviving site in
//! its relative order (it only removes whole subtrees, splices an arm in place of its `match`,
//! wraps or retypes values, and inserts unconditional traps), so the certificate of a rewritten
//! function is re-anchored exactly:
//!
//! * before the rewrite, the function's sites are numbered and must align with its certificate;
//! * every node of a removed subtree is recorded while it still sits at its original address, so
//!   the sites it held are known exactly ([`Tracker::delete_stmts`]);
//! * every inserted trap carries a unique marker local until the rewrite ends, so its fresh
//!   `Contract` site is told apart from any original trap ([`Tracker::trap`]);
//! * after the rewrite, the surviving original sites must be exactly the non-marker sites, in
//!   order, with equal kinds and callee clauses ([`crate::elide::BodyCert::remap`]).
//!
//! Anything else drops the function's certificate (it then elides no body check).

use crate::elide::BodyCert;
use crate::mir::refs::{LocalNames, expr_children, stmt_parts};
use crate::mir::sites::site_addr;
use crate::mir::{MirExpr, MirExprKind, MirFunction, MirStmt, MirType, ObligationSite, SiteKind, SiteNode, TRAP_CONTRACT, obligation_site_nodes};
use std::collections::{BTreeMap, BTreeSet};

/// What one function rewrite did.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub(super) struct Edits {
    pub changed: bool,
    pub dead_arms: usize,
    pub dead_returns: usize,
}

/// Removed site anchors and inserted-trap marker of one function rewrite.
#[derive(Debug)]
pub(super) struct Tracker {
    deleted: BTreeSet<SiteNode>,
    marker: String,
}

impl Tracker {
    // @sace-calls from_fn
    // @sace-calls fresh
    /// A tracker for `f` whose marker local no name of `f` spells.
    pub(super) fn for_fn(f: &MirFunction) -> Self {
        Self { deleted: BTreeSet::new(), marker: LocalNames::from_fn(f).fresh("$vthin.trap") }
    }

    /// The marker local of every trap inserted so far.
    pub(super) fn marker(&self) -> &str {
        &self.marker
    }

    // @sace-calls site_addr
    // @sace-calls delete_expr
    /// Record every node of `stmts` (about to be removed) at its current address.
    pub(super) fn delete_stmts(&mut self, stmts: &[MirStmt]) {
        for s in stmts {
            self.deleted.insert(SiteNode { addr: site_addr(s), stmt: true });
            let (exprs, bodies) = stmt_parts(s);
            for e in exprs {
                self.delete_expr(e);
            }
            for b in bodies {
                self.delete_stmts(b);
            }
        }
    }

    // @sace-calls site_addr
    /// Record every node of `e` (about to be removed) at its current address.
    pub(super) fn delete_expr(&mut self, e: &MirExpr) {
        self.deleted.insert(SiteNode { addr: site_addr(e), stmt: false });
        for c in expr_children(e) {
            self.delete_expr(c);
        }
    }

    /// An unconditional `TRAP_CONTRACT` trap for code proved unreachable, marked until
    /// [`Self::finish`].
    pub(super) fn trap(&self) -> MirStmt {
        MirStmt::TrapIf { cond: MirExpr::new(MirType::Bool, MirExprKind::Local(self.marker.clone())), code: TRAP_CONTRACT }
    }

    // @sace-calls vt_unmark
    /// Turn every marked trap of `f` into `TrapIf(true)`, returning their site anchors.
    pub(super) fn finish(&self, f: &mut MirFunction) -> BTreeSet<SiteNode> {
        let mut marks = BTreeSet::new();
        vt_unmark(&mut f.body, &self.marker, &mut marks);
        marks
    }
}

/// Unmark every marked trap of `stmts` (in place: a trap keeps its address).
fn vt_unmark(stmts: &mut [MirStmt], marker: &str, marks: &mut BTreeSet<SiteNode>) {
    for s in stmts.iter_mut() {
        let addr = site_addr(&*s);
        match s {
            MirStmt::TrapIf { cond, .. } if matches!(&cond.kind, MirExprKind::Local(n) if n == marker) => {
                cond.kind = MirExprKind::Bool(true);
                marks.insert(SiteNode { addr, stmt: true });
            }
            MirStmt::If { then_body, else_body, .. } => {
                vt_unmark(then_body, marker, marks);
                vt_unmark(else_body, marker, marks);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => vt_unmark(body, marker, marks),
            MirStmt::Match { arms, .. } => arms.iter_mut().for_each(|a| vt_unmark(&mut a.body, marker, marks)),
            _ => {}
        }
    }
}

// @sace-calls for_fn
// @sace-calls requires_count
// @sace-calls obligation_site_nodes
// @sace-calls finish
// @sace-calls reanchor
/// Run `edit` on `f`, then re-anchor (or drop) `f`'s certificate in `certs`.
///
/// # Errors
///
/// Whatever `edit` fails with (the caller reverts the whole module).
pub(super) fn tracked(f: &mut MirFunction, certs: &mut BTreeMap<String, BodyCert>, edit: impl FnOnce(&mut MirFunction, &mut Tracker) -> Result<Edits, String>) -> Result<Edits, String> {
    let mut tr = Tracker::for_fn(f);
    let cert = certs.get(&f.name).cloned();
    let before = cert.as_ref().map(|c| obligation_site_nodes(f, &|callee| c.requires_count(callee)));
    let edits = edit(f, &mut tr)?;
    let marks = tr.finish(f);
    if let (true, Some(cert), Some(before)) = (edits.changed, cert, before) {
        let after = obligation_site_nodes(f, &|callee| cert.requires_count(callee));
        match reanchor(&cert, &before, &tr.deleted, &after, &marks) {
            Some(c) => certs.insert(f.name.clone(), c),
            None => certs.remove(&f.name),
        };
    }
    Ok(edits)
}

// @sace-calls aligned
// @sace-calls remap
/// `cert` re-anchored from the `before` sites to the `after` sites (see the module docs).
fn reanchor(cert: &BodyCert, before: &[(ObligationSite, SiteNode)], deleted: &BTreeSet<SiteNode>, after: &[(ObligationSite, SiteNode)], marks: &BTreeSet<SiteNode>) -> Option<BodyCert> {
    if !cert.aligned(before) {
        return None;
    }
    let mut survivors = before.iter().enumerate().filter(|(_, (_, node))| !deleted.contains(node)).map(|(i, _)| i);
    let mut map = BTreeMap::new();
    for (j, (site, node)) in after.iter().enumerate() {
        if marks.contains(node) {
            if site.kind != SiteKind::Contract {
                return None;
            }
            continue;
        }
        map.insert(survivors.next()?, j);
    }
    if survivors.next().is_some() {
        return None;
    }
    cert.remap(after, &map)
}

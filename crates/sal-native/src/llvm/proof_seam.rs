//! LLVM consumer of the shared proof seam ([`sal_mir::elide`]): certified-node lookups for the
//! emitter, `-g` span carrying for the `f$proved` clones, proved-total thinning, and Wave 4D
//! constant specialization that keeps the certified nodes aligned ([`ll_specialize`]).
//!
//! Certificates, clones and the total analysis live in `sal-mir` (one fail-closed authority for
//! every backend). This module only decides what the LLVM IR says about them:
//!
//! * a check whose node is certified is emitted without its trap branch ([`FnEmitter::ll_certified`]);
//! * a proved-total function ([`sal_mir::elide::ProofLink::is_total`]) joins attribute group
//!   `#1` = [`TOTAL_ATTRS`], unless its emitted definition still reaches a trap or the runtime
//!   ([`ll_keep_total`], defense in depth: the `SAL-MIR` analysis never lets that happen);
//! * a module whose every function is proved total, with no definition reaching a trap, omits
//!   the `@.sal.trap` stub and its `@abort` declaration ([`ll_trailer`]), so the object no
//!   longer imports `abort`.

use super::debug::{LlDebug, push_trap_stub};
use super::func::FnEmitter;
use super::{LlvmOptLevel, ModState};
use sal_core::ast::Module;
use sal_mir::debug_map::MirDebugMap;
use sal_mir::elide::{CloneLowering, Elided, ProofLink, link_proved};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirError, MirExpr, MirModule, MirStmt, SiteNode};
use sal_mir::opt::link_proved_thin;
use std::fmt::Write as _;

/// LLVM function attributes of a proved-total `effects none` function: no unwinding, always
/// returns, safe to execute speculatively on any argument, touches no caller-visible memory.
pub(super) const TOTAL_ATTRS: &str = "nounwind willreturn speculatable memory(none)";

/// Clone lowering of the LLVM backend: with `-g`, each `f$proved` clone keeps the statement
/// spans of its `requires`-free body.
pub(super) struct LlClones<'d> {
    dbg: Option<&'d mut LlDebug>,
    spans: Option<MirDebugMap>,
}

impl<'d> LlClones<'d> {
    pub(super) fn new(dbg: Option<&'d mut LlDebug>) -> Self {
        Self { dbg, spans: None }
    }
}

impl CloneLowering for LlClones<'_> {
    // @sace-calls lower_free
    fn lower_free(&mut self, module: &Module, entries: Option<&[&str]>) -> Result<MirModule, MirError> {
        let (mir, spans) = LlDebug::lower_free(self.dbg.as_deref(), module, entries)?;
        self.spans = spans;
        Ok(mir)
    }

    // @sace-calls adopt_clone
    fn adopt_clone(&mut self, original: &str, clone: &str) {
        if let (Some(d), Some(spans)) = (self.dbg.as_deref_mut(), &self.spans) {
            d.adopt_clone(spans, original, clone);
        }
    }
}

// @sace-calls link_proved
// @sace-calls link_proved_thin
// @sace-calls lines
/// [`link_proved`] for the LLVM backend, after Wave 4A variant thinning
/// ([`sal_mir::opt::variant_thin`]: dead `Err` / `None` paths pruned, internal always-`Ok` /
/// `Some` helpers unboxed, single-variant internal choices erased) unless `-g` is on (its spans
/// are numbered on the module as lowered). The thinning report follows the link's lines.
pub(super) fn ll_link_proved(mir: &mut MirModule, el: &mut Elided, entries: Option<&[&str]>, dbg: Option<&mut LlDebug>) -> Result<ProofLink, MirError> {
    let mut clones = LlClones::new(dbg);
    if clones.dbg.is_some() {
        return link_proved(mir, el, entries, &mut clones);
    }
    let (mut link, thin) = link_proved_thin(mir, el, entries, &mut clones)?;
    link.lines.extend(thin.lines());
    Ok(link)
}

impl FnEmitter<'_> {
    /// `true` when the `kind` check of expression `e` is certified (see the module docs).
    pub(super) fn ll_certified(&self, e: &MirExpr, kind: SiteKind) -> bool {
        self.st.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kind))
    }

    /// `true` when the `kind` check of statement `s` (an `arraySet`) is certified.
    pub(super) fn ll_certified_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.st.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }
}

// @sace-calls thin_module
// @sace-calls carry_proved
/// Wave 4 thinning ([`sal_mir::opt`]) of the executable `SAL-MIR` an LLVM build emits, after
/// [`ll_specialize`]. Every LLVM build is `--release` or `--size`; the certified nodes are
/// carried along ([`sal_mir::opt::int_narrow::carry_proved`]).
pub(super) fn ll_thin((mut mir, mut link, dbg): super::Lowered) -> Result<super::Lowered, super::LlvmError> {
    let profile = sal_mir::opt::ThinProfile { proofs: !link.nodes.is_empty(), ..sal_mir::opt::ThinProfile::release() };
    if let Some(report) = sal_mir::opt::thin_module(&mut mir, profile, &sal_mir::opt::NarrowConfig::default())? {
        sal_mir::opt::int_narrow::carry_proved(&mut link.nodes, &report);
    }
    Ok((mir, link, dbg))
}

// @sace-calls specialize_constants
// @sace-calls certify_exclusive_boxes
/// Wave 4D constant / policy specialization of a lowered release module
/// ([`sal_mir::opt::specialize`]) with the certified nodes kept aligned. A clone of a
/// proved-total function is total too: it computes exactly that function on its constant
/// arguments; the `excl_cow` table is recomputed so the clones get theirs. Skipped with `-g`,
/// whose statement spans number the unspecialized bodies.
pub(super) fn ll_specialize((mut mir, mut link, dbg): super::Lowered) -> super::Lowered {
    if dbg.is_none() {
        let report = sal_mir::opt::specialize_constants(&mut mir, Some(&mut link.nodes));
        if !report.clones.is_empty() {
            sal_mir::excl_cow::certify_exclusive_boxes(&mut mir);
        }
        for (clone, original) in report.clones {
            if link.total.contains(&original) {
                link.total.insert(clone);
            }
        }
    }
    (mir, link, dbg)
}

/// Finalize emitted function definitions, downgrading any `#1` function whose IR reaches the
/// trap stub, `abort`, a `sal_rt_*` runtime builtin, or any private module global (`@.sal.str.*`
/// / `@.sal.const.*` memory, which `memory(none)` forbids reading) back to `#0`, and propagating
/// downgrades backward along `graph.edges` to every transitive caller.
/// Returns `(joined_bodies, all_kept_total)`.
pub(super) fn ll_keep_total(
    entries: Vec<(&str, String, bool)>,
    graph: &super::inline::LlCallGraph<'_>,
) -> (String, bool) {
    let mut downgraded: std::collections::BTreeSet<&str> = entries
        .iter()
        .filter(|(_, text, total)| {
            *total && ["@.sal.", "@abort", "@sal_rt_", "@\"sal_rt_"].iter().any(|s| text.contains(s))
        })
        .map(|(name, _, _)| *name)
        .collect();
    if !downgraded.is_empty() {
        loop {
            let mut changed = false;
            for (&caller, callees) in &graph.edges {
                if !downgraded.contains(caller) && callees.iter().any(|c| downgraded.contains(c)) {
                    downgraded.insert(caller);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    let kept_all = !entries.is_empty() && entries.iter().all(|(name, _, total)| *total && !downgraded.contains(name));
    let mut bodies = String::new();
    for (name, text, total) in entries {
        if total && downgraded.contains(name) {
            bodies.push_str(&text.replace("#1 {\n", "#0 {\n"));
        } else {
            bodies.push_str(&text);
        }
        bodies.push('\n');
    }
    (bodies, kept_all)
}

// @sace-calls push_trap_stub
/// Append the trap stub (omitted with its `@abort` declaration when `all_total`, without `-g`,
/// and no definition of `bodies` reaches it) and the attribute groups: `#0` for every function,
/// `#1` ([`TOTAL_ATTRS`]) when a proved-total definition uses it.
pub(super) fn ll_trailer(out: &mut String, st: &ModState, bodies: &str, opt: LlvmOptLevel, all_total: bool) {
    let trap_free = all_total && st.dbg.is_none() && !bodies.contains("@.sal.trap") && !bodies.contains("@abort");
    if !trap_free {
        push_trap_stub(out, st);
    }
    let size = if opt == LlvmOptLevel::Oz { " optsize minsize" } else { "" };
    let _ = writeln!(out, "\nattributes #0 = {{ nounwind{size} }}");
    if bodies.contains("#1 {\n") {
        let _ = writeln!(out, "attributes #1 = {{ {TOTAL_ATTRS}{size} }}");
    }
}

#[cfg(test)]
mod ll_proof_seam_tests {
    use crate::llvm::{LlvmOptLevel, emit_ir_proved};
    use sal_mir::elide::{ProofLink, certified_nodes_for_test};
    use sal_mir::fir::SiteKind;
    use sal_mir::mir::lower_module_to_mir;

    /// Exercise the consumer independently of FIR support for mutable views.
    #[test]
    fn slice_checks_are_node_and_kind_specific() -> Result<(), String> {
        let src = "function f(edit s: Slice<Int>, i: Int, j: Int) returns Unit
          sliceSet(edit s, i, sliceGet(s, j))
        end";
        let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let mir = lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let slice = SiteKind::SliceBounds;
        for (kind, proved, checks) in [
            (slice, &[0][..], 1), (slice, &[1][..], 1), (slice, &[0, 1][..], 0),
            (SiteKind::ArrayBounds, &[0, 1][..], 2),
        ] {
            let nodes = certified_nodes_for_test(&mir, "f", &[], &[slice, kind], proved);
            // The RHS read precedes the store in the MIR site walk.
            if let [index] = proved {
                assert_eq!(nodes.keys().map(|(node, _)| node.stmt).collect::<Vec<_>>(), [*index == 1]);
            }
            let link = ProofLink { nodes, ..ProofLink::default() };
            let ir = emit_ir_proved(&mir, LlvmOptLevel::O3, None, link, None).map_err(|e| e.to_string())?;
            // Count access guards in the implementation, not C entry validation.
            let (entry, ir) = ir.split_once("define internal i64 @\".sal.body.f\"(").ok_or("missing body")?;
            // One unsigned limit rejects both negative lengths and signed byte overflow.
            assert!(entry.contains("1152921504606846975"), "{entry}");
            for (guard, count) in [("icmp ugt i64", 1), ("icmp ne i64", 2), ("icmp eq i64", 2)] {
                assert_eq!(entry.matches(guard).count(), count, "{entry}");
            }
            assert_eq!(ir.matches("icmp uge i64").count(), checks, "{ir}");
            for guard in ["icmp slt i64", "icmp ne i64", "icmp eq ptr"] {
                assert_eq!(ir.matches(guard).count(), 0, "{ir}");
            }
        }
        Ok(())
    }
}

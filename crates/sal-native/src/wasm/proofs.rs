//! Certified proof-fact consumption for the WebAssembly 1.0 backend.
//!
//! Consumes the shared `SAL-MIR` proof seam ([`sal_mir::elide`]) with the same fail-closed
//! rules as every backend: exact `FIR` hash matching for `TargetId::Wasm`, exact `SiteNode`
//! alignment, and `FactTrust::Certified` body elision.

#![forbid(unsafe_code)]

use super::lower::WasmEmitter;
use super::{WasmBuildOptions, WasmError, mir_error, prepare_mir};
use sal_mir::elide::{ElisionReport, PlainLowering, ProvedNodes, elide_proved_for_target};
use sal_core::ast::Module;
use sal_mir::facts::ProvedFacts;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirModule, MirStmt, SiteNode};
use sal_mir::opt::link_proved_thin;

// @sace-calls thin_module
// @sace-calls carry_proved
// @sace-calls mir_error
/// Wave 4 thinning ([`sal_mir::opt`]) of the `SAL-MIR` [`lower_wasm_mir_with_proofs`] returns, for
/// a `--release`, `--size` or `--proofs` build only (never a dev build: the Fast-Path Firewall),
/// carrying the certified `nodes` along ([`sal_mir::opt::int_narrow::carry_proved`]).
///
/// # Errors
///
/// Returns [`WasmError`] if a thinning pass fails after its own verification succeeded.
pub(super) fn wasm_thin(mir: &mut MirModule, opts: &WasmBuildOptions, nodes: &mut ProvedNodes) -> Result<(), WasmError> {
    let profile = sal_mir::opt::ThinProfile { release: opts.release, size: opts.opt_size, proofs: opts.proved_facts.is_some() };
    if let Some(report) = sal_mir::opt::thin_module(mir, profile, &sal_mir::opt::NarrowConfig::default()).map_err(mir_error)? {
        sal_mir::opt::int_narrow::carry_proved(nodes, &report);
    }
    Ok(())
}

// @sace-calls elide_proved_for_target
// @sace-calls prepare_mir
// @sace-calls link_proved_thin
// @sace-calls mir_error
// @sace-calls certify_exclusive_boxes
// @sace-calls fuse_linked
// @sace-calls specialize_constants
// @sace-calls promote_stack_locals
// @sace-calls promote_stack_locals_except
/// Lower `module` to WASM-resolved `SAL-MIR`, applying `opts.proved_facts` fail-closed when set;
/// `--release` / `--size` / `--proofs` builds also certify `Exclusive` `Own` boxes (`excl_cow`),
/// and `--release` / `--size` builds with facts fuse certified pure loops (`fuse`). In between,
/// the same builds run Wave 4D constant specialization ([`sal_mir::opt::specialize`]) with the
/// certified nodes kept aligned, so `excl_cow` also covers the clones. Every build with facts
/// variant-thins first ([`sal_mir::opt::variant_thin`]).
pub(super) fn lower_wasm_mir_with_proofs(
    module: &Module,
    entries: Option<&[&str]>,
    opts: &WasmBuildOptions,
) -> Result<(MirModule, ProvedNodes), WasmError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Wasm);
    let Some(facts) = opts.proved_facts.as_ref() else {
        let mut mir = sal_mir::mir::lower_module_to_mir(&resolved, entries).map_err(mir_error)?;
        if opts.release || opts.opt_size {
            sal_mir::stack_promo::promote_stack_locals(&mut mir);
        }
        prepare_mir(&mut mir, &resolved, entries);
        if opts.release || opts.opt_size {
            sal_mir::opt::specialize_constants(&mut mir, None);
            sal_mir::excl_cow::certify_exclusive_boxes(&mut mir);
        }
        return Ok((mir, ProvedNodes::new()));
    };
    let mut el = elide_proved_for_target(&resolved, sal_core::TargetId::Wasm, facts, entries, opts.elide_smt);
    let mut mir = sal_mir::mir::lower_module_to_mir(&el.module, entries).map_err(mir_error)?;
    // Certified bodies keep their heap calls: promotion would misalign their proved sites.
    sal_mir::stack_promo::promote_stack_locals_except(&mut mir, &el.certs.keys().cloned().collect());
    prepare_mir(&mut mir, &el.module, entries);
    let (link, _) = link_proved_thin(&mut mir, &mut el, entries, &mut PlainLowering).map_err(mir_error)?;
    let mut link = sal_mir::fuse::fuse_linked(link, &mut mir, opts.release || opts.opt_size);
    sal_mir::opt::specialize_constants(&mut mir, Some(&mut link.nodes));
    sal_mir::excl_cow::certify_exclusive_boxes(&mut mir);
    Ok((mir, link.nodes))
}

// @sace-calls elide_proved_for_target
// @sace-calls prepare_mir
// @sace-calls link_proved_thin
// @sace-calls lines
// @sace-calls mir_error
// @sace-calls promote_stack_locals_except
/// Report elided contracts, certified body checks and variant thinning for a `TargetId::Wasm`
/// build.
///
/// # Errors
///
/// Returns [`WasmError`] if lowering the module to `SAL-MIR` or linking proved sites fails.
pub fn proved_report(
    module: &Module,
    facts: &ProvedFacts,
    entries: Option<&[&str]>,
    allow_smt: bool,
) -> Result<(ElisionReport, Vec<String>), WasmError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Wasm);
    let mut el = elide_proved_for_target(&resolved, sal_core::TargetId::Wasm, facts, entries, allow_smt);
    let mut mir = sal_mir::mir::lower_module_to_mir(&el.module, entries).map_err(mir_error)?;
    // Certified bodies keep their heap calls: promotion would misalign their proved sites.
    sal_mir::stack_promo::promote_stack_locals_except(&mut mir, &el.certs.keys().cloned().collect());
    prepare_mir(&mut mir, &el.module, entries);
    let (mut link, thin) = link_proved_thin(&mut mir, &mut el, entries, &mut PlainLowering).map_err(mir_error)?;
    link.lines.extend(thin.lines());
    Ok((el.report, link.lines))
}

impl WasmEmitter<'_> {
    /// `true` when the `kind` check of expression `e` is certified for WASM check elision.
    pub(super) fn wasm_proved(&self, e: &MirExpr, kind: SiteKind) -> bool {
        self.ctx.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kind))
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    pub(super) fn wasm_proved_stmt(&self, s: &MirStmt, kind: SiteKind) -> bool {
        self.ctx.proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sal_mir::facts::{FactTrust, FnFacts, fir_fn_hash};

    #[test]
    fn wasm_proofs_empty_and_mismatched_hashes_fail_closed() -> Result<(), Box<dyn std::error::Error>> {
        let src = "function addBounded(x: Int32) returns Int32\n\
                   requires x >= 0 and x <= 100\n\
                   ensures result >= 1\n\
                   do return x + 1 end\n";
        let module = sal_core::parse_module(src).map_err(|e| format!("{e}"))?;
        sal_core::check_module(&module).map_err(|e| format!("{e}"))?;

        let empty = ProvedFacts::default();
        let (rep, lines) = proved_report(&module, &empty, Some(&["addBounded"]), false)?;
        assert!(rep.elided.is_empty());
        assert!(lines.is_empty());

        let spec = sal_mir::spec::lower_module_to_spec_mir(&module, Some(&["addBounded"]))
            .map_err(|e| format!("{e}"))?;
        let (fir, skipped) = sal_mir::fir::lower_spec_to_fir_partial(&spec);
        assert!(skipped.is_empty());
        let f = &fir.functions[0];
        let mut stale = ProvedFacts::default();
        let mut bad_hash = fir_fn_hash(&fir, f);
        bad_hash[0] ^= 0xff;
        stale.functions.insert(
            f.name.clone(),
            FnFacts {
                fir_hash: bad_hash,
                elide_sites: f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect(),
            },
        );
        let (rep2, lines2) = proved_report(&module, &stale, Some(&["addBounded"]), true)?;
        assert!(rep2.elided.is_empty());
        assert!(lines2.is_empty());
        assert!(rep2.notes.iter().any(|n| n.contains("FIR hash mismatch")));
        Ok(())
    }
}

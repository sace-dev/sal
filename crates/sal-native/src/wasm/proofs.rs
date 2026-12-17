//! Certified proof-fact consumption for the WebAssembly 1.0 backend.
//!
//! Temporary direct bridge onto `crate::llvm::{elide, elide_body}` before Step 0 lifts both into
//! `sal-mir::elide`. All soundness rules stay identical: fail-closed `FIR` hash matching for
//! `TargetId::Wasm`, exact `SiteNode` alignment, and `FactTrust::Certified` body elision.

#![forbid(unsafe_code)]

use super::lower::WasmEmitter;
use super::{WasmBuildOptions, WasmError, mir_error, prepare_mir};
use crate::llvm::elide::{ElisionReport, elide_proved};
use crate::llvm::elide_body::{ProvedNodes, link_proved};
use sal_core::ast::Module;
use sal_mir::facts::ProvedFacts;
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirModule, MirStmt, SiteNode};

// @sace-calls elide_proved
// @sace-calls prepare_mir
// @sace-calls link_proved
// @sace-calls mir_error
/// Lower `module` to WASM-resolved `SAL-MIR`, applying `opts.proved_facts` fail-closed when set.
pub(super) fn lower_wasm_mir_with_proofs(
    module: &Module,
    entries: Option<&[&str]>,
    opts: &WasmBuildOptions,
) -> Result<(MirModule, ProvedNodes), WasmError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Wasm);
    let Some(facts) = opts.proved_facts.as_ref() else {
        let mut mir = sal_mir::mir::lower_module_to_mir(&resolved, entries).map_err(mir_error)?;
        prepare_mir(&mut mir, &resolved, entries);
        return Ok((mir, ProvedNodes::new()));
    };
    let el = elide_proved(&resolved, sal_core::TargetId::Wasm, facts, entries, opts.elide_smt);
    let mut mir = sal_mir::mir::lower_module_to_mir(&el.module, entries).map_err(mir_error)?;
    prepare_mir(&mut mir, &el.module, entries);
    let (proved, _lines) = link_proved(&mut mir, &el, entries, None).map_err(mir_error)?;
    Ok((mir, proved))
}

// @sace-calls elide_proved
// @sace-calls prepare_mir
// @sace-calls link_proved
// @sace-calls mir_error
/// Report elided contracts and certified body checks for a `TargetId::Wasm` build.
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
    let el = elide_proved(&resolved, sal_core::TargetId::Wasm, facts, entries, allow_smt);
    let mut mir = sal_mir::mir::lower_module_to_mir(&el.module, entries).map_err(mir_error)?;
    prepare_mir(&mut mir, &el.module, entries);
    let (_proved, lines) = link_proved(&mut mir, &el, entries, None).map_err(mir_error)?;
    Ok((el.report, lines))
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

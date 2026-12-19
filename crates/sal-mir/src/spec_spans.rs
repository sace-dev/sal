//! Diagnostic-only SAL source spans of the spec view (where `sal prove` locates a site).
//!
//! [`lower_module_to_spec_mir_spanned`] builds exactly the [`SpecModule`] that
//! [`lower_module_to_spec_mir`](crate::spec::lower_module_to_spec_mir) builds, then lowers its
//! (post-mono, contract-predicate) module once more with `-g` span markers (see
//! [`crate::debug_map`]) and keeps the statement spans of every function whose marked lowering
//! strips back to the very same `SAL-MIR`. A clause predicate is declared at its clause, so
//! its spans are the clause's. Spans never reach the spec `SAL-MIR`, `FIR`, the canonical
//! `FIR` printer or a proof-cache hash: they only locate diagnostics, so moving a function
//! (blank lines, comments) moves its spans and changes nothing else.

use crate::mir::sites::SitePart;
use crate::mir::{MirError, MirModule};
use crate::spec::SpecModule;
use sal_core::ast::{Module, Span};
use std::collections::BTreeMap;

/// Source spans of one spec view (lines of the module as parsed: a multi-file projection maps
/// them to files with [`crate::debug_map::DebugSources::locate`]).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SpecSpans {
    /// `SAL-MIR` function name -> its declaration span (a clause predicate: its clause's span).
    pub decls: BTreeMap<String, Span>,
    /// `SAL-MIR` function name -> the span of each statement, in
    /// [`crate::debug_map::for_each_stmt`] pre-order (`None`: no source statement).
    pub stmts: BTreeMap<String, Vec<Option<Span>>>,
}

impl SpecSpans {
    /// The declaration span of `function` (`None`: unknown or synthesized without one).
    #[must_use]
    pub fn decl(&self, function: &str) -> Option<Span> {
        self.decls.get(function).copied().filter(|s| s.line > 0)
    }

    /// The span of `part` of `owner` (a function or a `law` of `spec`): the owner's declaration
    /// for its body, else the declaration of the clause predicate (the clause itself).
    #[must_use]
    pub fn clause_span(&self, spec: &SpecModule, owner: &str, part: SitePart) -> Option<Span> {
        let law = spec.laws.iter().find(|l| l.name == owner);
        let contract = spec.contract(owner);
        let (list, i) = match part {
            SitePart::Body => return self.decl(owner),
            SitePart::Requires(i) => (contract.map(|c| &c.requires).or(law.map(|l| &l.requires)), i),
            SitePart::Ensures(i) => (contract.map(|c| &c.ensures).or(law.map(|l| &l.ensures)), i),
        };
        list.and_then(|l| l.get(usize::try_from(i).ok()?)).and_then(|p| self.decl(p))
    }
}

/// Spans of the `plain` lowering of `module` (`roots`: its `--entry` roots): `module` lowered
/// again with span markers, keeping only functions whose marked lowering equals `plain`'s.
pub(crate) fn spec_record_spans(module: &Module, roots: Option<&[&str]>, plain: &MirModule) -> SpecSpans {
    let mut lowered = crate::debug_map::LoweredSpans::default();
    let Ok(marked) = crate::mir::lower_module_to_mir_spanned(module, roots, Some(&mut lowered), false) else {
        return SpecSpans::default();
    };
    let mut out = SpecSpans::default();
    for f in &plain.functions {
        if marked.function(&f.name) != Some(f) {
            continue;
        }
        if let Some(d) = lowered.decls.get(&f.name) {
            out.decls.insert(f.name.clone(), *d);
        }
        if let Some(s) = lowered.stmts.remove(&f.name) {
            out.stmts.insert(f.name.clone(), s);
        }
    }
    out
}

// @sace-calls spec_lower
/// [`lower_module_to_spec_mir`](crate::spec::lower_module_to_spec_mir) plus the diagnostic-only
/// [`SpecSpans`] of the result (see the module docs).
///
/// # Errors
/// Exactly those of [`lower_module_to_spec_mir`](crate::spec::lower_module_to_spec_mir).
pub fn lower_module_to_spec_mir_spanned(module: &Module, entries: Option<&[&str]>) -> Result<(SpecModule, SpecSpans), MirError> {
    crate::spec::spec_lower(module, entries, true).map(|(spec, spans)| (spec, spans.unwrap_or_default()))
}

#[cfg(test)]
mod tests {
    use super::*;

    const SRC: &str = "function add(x: Int32, y: Int32) returns Int32\n  requires x < 100\n  ensures result > x\n  return x + y\nend\n";

    fn parsed(src: &str) -> Module {
        sal_core::parse_module(src).unwrap_or(Module { items: Vec::new() })
    }

    fn spanned(src: &str) -> (SpecModule, SpecSpans) {
        lower_module_to_spec_mir_spanned(&parsed(src), None).unwrap_or_default()
    }

    #[test]
    fn spans_locate_clauses_and_never_change_the_spec_view() {
        let (spec, spans) = spanned(SRC);
        assert!(spec.mir.function("add").is_some(), "the module lowers");
        let plain = crate::spec::lower_module_to_spec_mir(&parsed(SRC), None);
        assert_eq!(plain.as_ref().ok(), Some(&spec), "the spanned spec view is the plain one");
        assert_eq!(spans.clause_span(&spec, "add", SitePart::Body).map(|s| s.line), Some(1));
        assert_eq!(spans.clause_span(&spec, "add", SitePart::Requires(0)).map(|s| s.line), Some(2));
        assert_eq!(spans.clause_span(&spec, "add", SitePart::Ensures(0)).map(|s| s.line), Some(3));
        let shifted = spanned(&format!("\n\n\n{SRC}"));
        assert_eq!(shifted.0, spec, "blank lines never change the spec view");
        assert_eq!(shifted.1.clause_span(&spec, "add", SitePart::Ensures(0)).map(|s| s.line), Some(6));
    }
}

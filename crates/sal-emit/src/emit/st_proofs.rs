//! Certified `sal emit st --proofs` check elision for the IEC 61131-3 Structured Text emitter.
//!
//! Consumes the shared `SAL-MIR` proof seam ([`sal_mir::elide`]) with the fail-closed rules of
//! every backend: facts count only on an exact `FIR` hash match of the module resolved for
//! [`TargetId::St`] (a `target(st)` override verifies under its own spec name), certificates
//! align exactly with the executable `SAL-MIR` emitted here, and body checks are dropped only
//! for `Certified` sites. A certified arithmetic, division, shift, rotate, cast or bounds site
//! emits plain ST (no helper `FUNCTION`, no `SAL_FAULT` / `SAL_FAULT_CODE` raise and no guard
//! after it), and a certified contract `TrapIf` emits nothing, which lowers the worst-case
//! scan-cycle time. Every other site keeps its checked helper.

#![forbid(unsafe_code)]

use super::st_checked::{TARGET, st_int_width};
use super::st_expr::StFn;
use crate::emit::mir_common::lower_for_emit;
use crate::emit::{EmitError, EmitProofs, unsupported};
use sal_core::TargetId;
use sal_core::ast::{BinOp, Module};
use sal_core::numeric::IntWidth;
use sal_mir::elide::{PlainLowering, elide_proved_for_target, link_proved};
use sal_mir::fir::SiteKind;
use sal_mir::mir::{MirExpr, MirStmt, SiteNode};
use std::fmt::Write as _;

/// Emit `module` as Structured Text with every check `proofs` certifies for `TargetId::St`
/// dropped (contract clauses, `f$proved` call sites, and body checks).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct Structured Text cannot soundly lower.
// @sace-calls elide_proved_for_target
// @sace-calls st_ast_gate
// @sace-calls lower_for_emit
// @sace-calls link_proved
// @sace-calls emit_st_mir
pub fn emit_st_with_proofs(module: &Module, proofs: &EmitProofs<'_>) -> Result<String, EmitError> {
    let el = elide_proved_for_target(module, TargetId::St, proofs.facts, proofs.entries, proofs.allow_smt);
    super::st_ast_gate(&el.module)?;
    // Lowered exactly like the unproved path (and the clones, through `PlainLowering`, alike);
    // certified nodes are addresses in this very `mir`, which is emitted without being moved.
    let mut mir = lower_for_emit(&el.module, TARGET)?;
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    super::emit_st_mir(&mir, &link.nodes)
}

/// Site kinds of the checked integer operator `op` on `w`, in check order (empty when `op`
/// has no check): a node is elided only when every one of them is certified.
#[must_use]
pub fn st_op_sites(op: BinOp, w: IntWidth) -> &'static [SiteKind] {
    match (op, w.is_signed()) {
        (BinOp::Add, _) => &[SiteKind::AddOverflow],
        (BinOp::Sub, _) => &[SiteKind::SubOverflow],
        (BinOp::Mul, _) => &[SiteKind::MulOverflow],
        (BinOp::Div, true) => &[SiteKind::DivZero, SiteKind::DivOverflow],
        (BinOp::Div, false) => &[SiteKind::DivZero],
        (BinOp::Rem, true) => &[SiteKind::RemZero, SiteKind::RemOverflow],
        (BinOp::Rem, false) => &[SiteKind::RemZero],
        _ => &[],
    }
}

/// A fault-free helper `FUNCTION` (certified sites only): `inputs`, no `SAL_FAULT` parameters,
/// no entry guard, then `body` lines.
#[must_use]
pub fn st_pure_function(name: &str, ret: &str, inputs: &[(&str, &str)], body: &str) -> String {
    let mut text = format!("FUNCTION {name} : {ret}\nVAR_INPUT\n");
    for (input, ty) in inputs {
        let _ = writeln!(text, "    {input} : {ty};");
    }
    let _ = write!(text, "END_VAR\n{body}END_FUNCTION\n\n");
    text
}

/// `SAL_<REAL|LREAL>_TO_<T>_NC`: the checked conversion's `TRUNC` (always into a 64-bit result,
/// see `emit_float_cast_helper`) for a cast certified to be in range, with no range test.
// @sace-calls st_int_width
#[must_use]
pub fn st_float_to_int_unchecked(is_f32: bool, dst: IntWidth) -> (String, String) {
    let src = if is_f32 { "REAL" } else { "LREAL" };
    let dt = st_int_width(dst);
    let name = format!("SAL_{src}_TO_{dt}_NC");
    let wide = if dst.is_signed() { "LINT" } else { "ULINT" };
    let (vars, assign) = if dt == wide {
        (String::new(), format!("    {name} := TRUNC(v);\n"))
    } else {
        (format!("VAR\n    t : {wide};\nEND_VAR\n"), format!("    t := TRUNC(v);\n    {name} := {wide}_TO_{dt}(t);\n"))
    };
    let text = format!("FUNCTION {name} : {dt}\nVAR_INPUT\n    v : {src};\nEND_VAR\n{vars}{assign}END_FUNCTION\n\n");
    (name, text)
}

impl StFn<'_> {
    /// `true` when every `kinds` check of node `node` is certified (counted in `elided`).
    fn elide_node(&mut self, node: SiteNode, kinds: &[SiteKind]) -> bool {
        let ok = !kinds.is_empty() && kinds.iter().all(|k| self.proved.contains_key(&(node, *k)));
        self.elided += usize::from(ok);
        ok
    }

    /// `true` when every `kinds` check of expression `e` is certified.
    // @sace-calls elide_node
    pub fn elide(&mut self, e: &MirExpr, kinds: &[SiteKind]) -> bool {
        self.elide_node(SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false }, kinds)
    }

    /// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified.
    // @sace-calls elide_node
    pub fn elide_stmt(&mut self, s: &MirStmt, kind: SiteKind) -> bool {
        self.elide_node(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, &[kind])
    }

    /// `name(args)` of a fault-free helper (registering its `text`): no temp, no guard.
    pub fn st_pure_call(&mut self, (name, text): (String, String), args: &str) -> String {
        self.trk.p111.insert(text);
        format!("{name}({args})")
    }
}

#[cfg(test)]
mod tests {
    use super::super::emit_st_mir;
    use super::{TARGET, lower_for_emit};
    use sal_mir::elide::certified_nodes_for_test;
    use sal_mir::fir::SiteKind;

    /// `FIR` cannot prove float casts yet: a hand-built certificate exercises the float path.
    #[test]
    fn certified_float_cast_uses_the_fault_free_conversion() -> Result<(), String> {
        let src = "function narrow(v: Float) returns Int32\n  return v as Int32\nend\n";
        let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let mir = lower_for_emit(&module, TARGET).map_err(|e| e.to_string())?;
        let plain = emit_st_mir(&mir, &certified_nodes_for_test(&mir, "narrow", &[], &[SiteKind::CastOverflow], &[])).map_err(|e| e.to_string())?;
        assert!(plain.contains("SAL_LREAL_TO_DINT(v, SAL_FAULT, SAL_FAULT_CODE)"), "{plain}");
        let nodes = certified_nodes_for_test(&mir, "narrow", &[], &[SiteKind::CastOverflow], &[0]);
        assert_eq!(nodes.len(), 1);
        let st = emit_st_mir(&mir, &nodes).map_err(|e| e.to_string())?;
        assert!(st.contains("SAL_LREAL_TO_DINT_NC(v)") && st.contains("t := TRUNC(v);"), "{st}");
        assert!(!st.contains("SAL_FAULT := TRUE") && !st.contains("SAL_LREAL_TO_DINT("), "{st}");
        Ok(())
    }
}

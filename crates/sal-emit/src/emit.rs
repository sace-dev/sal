mod c;
mod common;
mod js;
mod kotlin;
mod lean;
pub mod lean_refined;
mod mir_common;
mod mir_gate;
mod p111_walk;
mod p112;
mod p112_views;
mod quint;
mod rust;
mod st;
mod swift;
mod wgsl;

pub use c::{CAbi, CEmitOptions, emit_c_with_abi, emit_c_with_proofs};
pub use lean::{
    LEAN_PROOF_NS, LeanEmitOptions, LeanEmitted, LeanGoal, LeanGoalPlan, LeanGoalSet,
    LeanLoopCandidates, LeanTheoremTarget, emit_lean, emit_lean_from_module, emit_lean_goals,
    lean_proof_name, lean_rt_prelude_text,
};
pub use lean_refined::{
    LeanRefinedInt, emit_lean_refined_decls, extract_lean_refined_specs, inject_lean_refined_contracts,
    lean_int_type_name, lean_refined_bool_expr, lean_refined_hypothesis, lean_refined_pred_def,
    lean_refined_proof_tactic, lean_refined_prop, lean_refined_result_goal,
};
pub use js::{JsProvedEmit, emit_js_with_proofs};
pub use kotlin::emit_kotlin_with_proofs;
pub use quint::{QuintEmitOptions, emit_quint, emit_quint_from_module, quint_module_name};
pub use rust::{RustProvedEmit, emit_rust_with_proofs};
pub use sal_mir::targets::EmitTarget;
/// Every emitter's `--proofs` result: the source plus what was elided (C11, WGSL).
pub use wgsl::WgslProvedEmit as ProvedEmit;
pub use wgsl::{GpuStage, WgslProvedEmit, emit_glsl_from_module, emit_glsl_stage_from_module, emit_wgsl_from_module, emit_wgsl_stage_from_module, emit_wgsl_with_proofs};

/// All seven source-emitter targets in canonical capability-matrix order.
pub const ALL_EMIT_TARGETS: [EmitTarget; 7] = [
    EmitTarget::C,
    EmitTarget::Rust,
    EmitTarget::Swift,
    EmitTarget::Kotlin,
    EmitTarget::Js,
    EmitTarget::Wgsl,
    EmitTarget::St,
];

use common::{escape_quoted_str, unsupported};
use sal_core::ast::Module;
use std::fmt;
use sal_mir::facts::ProvedFacts;

/// The verified inputs of `sal emit <target> --proofs` (the `.facts` MAC is checked by the
/// caller, e.g. the shared CLI loader).
#[derive(Debug, Clone, Copy)]
pub struct EmitProofs<'a> {
    /// Proof facts (`sal prove --emit-facts`).
    pub facts: &'a ProvedFacts,
    /// Exported roots (`--entry`); `None` exports every function, so no `requires` is dropped.
    pub entries: Option<&'a [&'a str]>,
    /// `--elide=smt`: also admit `SmtChecked` facts for contract elision.
    pub allow_smt: bool,
}

/// Fail-closed error returned when a SAL module uses a construct a target emitter cannot soundly lower.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EmitError {
    Unsupported {
        target: &'static str,
        construct: String,
    },
}

impl fmt::Display for EmitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Unsupported { target, construct } => {
                write!(f, "target `{target}` does not support `{construct}`")
            }
        }
    }
}

impl std::error::Error for EmitError {}

/// Emit `module` as C11 source, or as its public header when `opts.emit_header` is set.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct C11 cannot soundly lower.
// @sace-calls emit_c_from_module
pub fn emit_c_with_options(module: &Module, opts: CEmitOptions) -> Result<String, EmitError> {
    let module = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::C11);
    c::emit_c_from_module(&module, opts)
}

/// Emit `module` for `target`; every target owns its whole pipeline in `emit/<target>*.rs`.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct `target` cannot soundly lower.
// @sace-calls emit_c_from_module
// @sace-calls emit_rust_from_module
// @sace-calls emit_swift_from_module
// @sace-calls emit_kotlin_from_module
// @sace-calls emit_js_from_module
// @sace-calls emit_st_from_module
// @sace-calls emit_wgsl_from_module
// @sace-calls emit_quint_from_module
// @sace-calls core_target
pub fn emit_module(module: &Module, target: EmitTarget) -> Result<String, EmitError> {
    let module = sal_core::resolve_module_for_target_cow(module, core_target(target));
    match target {
        EmitTarget::C => c::emit_c_from_module(&module, CEmitOptions::default()),
        EmitTarget::Rust => rust::emit_rust_from_module(&module),
        EmitTarget::Swift => swift::emit_swift_from_module(&module),
        EmitTarget::Kotlin => kotlin::emit_kotlin_from_module(&module),
        EmitTarget::Js => js::emit_js_from_module(&module),
        EmitTarget::St => st::emit_st_from_module(&module),
        EmitTarget::Wgsl => wgsl::emit_wgsl_from_module(&module),
        EmitTarget::Quint => quint::emit_quint_from_module(&module, None, &QuintEmitOptions::default()),
    }
}

/// [`emit_module`] under `--proofs`: every source emitter that consumes certified proofs
/// (`C`, `Wgsl`, `St`, `Rust`, `Swift`, `Kotlin`, `Js`) drops the checks `proofs` certify for its
/// own target (fail-closed: stale, forged, or unaligned facts elide nothing); targets that do not
/// consume proofs (`Glsl`, `Lean`, `Quint`) keep every check.
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct `target` cannot soundly lower.
// @sace-calls emit_c_with_proofs
// @sace-calls emit_wgsl_with_proofs
// @sace-calls emit_st_with_proofs
// @sace-calls emit_rust_with_proofs
// @sace-calls emit_swift_with_proofs
// @sace-calls emit_kotlin_with_proofs
// @sace-calls emit_js_with_proofs
// @sace-calls emit_module
pub fn emit_module_with_proofs(module: &Module, target: EmitTarget, proofs: &EmitProofs<'_>) -> Result<String, EmitError> {
    match target {
        EmitTarget::C => c::emit_c_with_proofs(module, CEmitOptions::default(), CAbi::Auto, proofs).map(|p| p.code),
        EmitTarget::Wgsl => wgsl::emit_wgsl_with_proofs(module, proofs.facts, proofs.allow_smt).map(|p| p.code),
        EmitTarget::Rust => rust::emit_rust_with_proofs(module, proofs).map(|p| p.code),
        EmitTarget::St => st::emit_st_with_proofs(module, proofs),
        EmitTarget::Swift => swift::emit_swift_with_proofs(module, proofs),
        EmitTarget::Kotlin => kotlin::emit_kotlin_with_proofs(module, proofs.facts, proofs.allow_smt).map(|(source, _, _)| source),
        EmitTarget::Js => js::emit_js_with_proofs(module, proofs.facts, proofs.allow_smt).map(|p| p.code),
        other => emit_module(module, other),
    }
}

/// The `sal_core` target an emitter resolves `target(...)` overrides and `FIR` hashes for.
/// [`EmitTarget::Quint`] (a model of `FIR` for `quint run` / `quint verify`, with no
/// capability-matrix row) takes the native resolution, as `--proofs` facts do.
#[must_use]
pub const fn core_target(target: EmitTarget) -> sal_core::TargetId {
    match target {
        EmitTarget::C => sal_core::TargetId::C11,
        EmitTarget::Rust => sal_core::TargetId::Rust,
        EmitTarget::Swift => sal_core::TargetId::Swift,
        EmitTarget::Kotlin => sal_core::TargetId::Kotlin,
        EmitTarget::Js => sal_core::TargetId::Js,
        EmitTarget::St => sal_core::TargetId::St,
        EmitTarget::Wgsl => sal_core::TargetId::Wgsl,
        EmitTarget::Quint => sal_core::TargetId::Native,
    }
}

mod float_math;

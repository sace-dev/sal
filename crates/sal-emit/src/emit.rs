mod c;
mod common;
mod js;
mod kotlin;
mod lean;
mod mir_common;
mod mir_gate;
mod p111_walk;
mod p112;
mod p112_views;
mod rust;
mod st;
mod swift;
mod wgsl;

pub use c::{CAbi, CEmitOptions, emit_c_with_abi};
pub use lean::{
    LEAN_PROOF_NS, LeanEmitOptions, LeanEmitted, LeanGoal, LeanGoalPlan, LeanGoalSet,
    LeanLoopCandidates, LeanTheoremTarget, emit_lean, emit_lean_from_module, emit_lean_goals,
    lean_proof_name, lean_rt_prelude_text,
};
pub use sal_mir::targets::EmitTarget;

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
    c::emit_c_from_module(module, opts)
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
pub fn emit_module(module: &Module, target: EmitTarget) -> Result<String, EmitError> {
    match target {
        EmitTarget::C => c::emit_c_from_module(module, CEmitOptions::default()),
        EmitTarget::Rust => rust::emit_rust_from_module(module),
        EmitTarget::Swift => swift::emit_swift_from_module(module),
        EmitTarget::Kotlin => kotlin::emit_kotlin_from_module(module),
        EmitTarget::Js => js::emit_js_from_module(module),
        EmitTarget::St => st::emit_st_from_module(module),
        EmitTarget::Wgsl => wgsl::emit_wgsl_from_module(module),
    }
}

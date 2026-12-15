//! Reproducible compiler quality checks for the Phase 0 burn-in suite.

mod boundary;
mod limits;
mod roundtrip;
mod swap;

pub use boundary::check_boundary_torture_matrix;
pub use limits::{check_adversarial_compiler_limits, run_adversarial_compiler_case};
pub(crate) use limits::{CLI_CASE_ARG, check_cli_compiler_limits};
pub use roundtrip::{check_compiler_determinism, check_roundtrip_idempotency};
pub use swap::check_live_hotswap_execution;

use sace_engine::LanguageAdapter;
use sace_model::Snapshot;
use sal_codegen::{EmitTarget, TARGET_SPECS};
use sal_sace::SalAdapter;

pub(crate) const TARGETS: [EmitTarget; 7] = {
    let mut out = [EmitTarget::C; 7];
    let (mut i, mut k) = (0, 0);
    while i < TARGET_SPECS.len() {
        if let Some(target) = TARGET_SPECS[i].emit_target {
            out[k] = target;
            k += 1;
        }
        i += 1;
    }
    assert!(k == out.len());
    out
};

// @sace-calls project
fn project(snapshot: &Snapshot) -> Result<String, String> {
    let mut source = String::new();
    let adapter = SalAdapter::new();
    for container in snapshot.containers.keys() {
        for text in adapter
            .project_container(snapshot, container)?
            .files
            .into_values()
        {
            source.push_str(&text);
            source.push('\n');
        }
    }
    Ok(source)
}

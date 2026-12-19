//! Shared helpers for `sal-prove` integration tests.

#![allow(dead_code)]

use sal_core::IntWidth;
use sal_mir::fir::{FirModule, SiteKind, lower_module_to_fir};
use sal_prove::interp::FirVal;
use sal_prove::smt::pool::{SolverInfo, SolverKind, detect_solver};
use sal_prove::tier0_module;
use std::path::PathBuf;

pub mod missing_tools;

/// The override environment variable `sal-prove` reads for `kind`'s binary.
pub const fn solver_env_var(kind: SolverKind) -> &'static str {
    match kind {
        SolverKind::Bitwuzla => "SAL_BITWUZLA",
        SolverKind::Z3 => "SAL_Z3",
    }
}

/// The detected `kind` solver; when it is missing, panics (fail closed) unless
/// `SAL_ALLOW_MISSING_TOOLS` explicitly allows skipping it, in which case `None`.
pub fn require_solver_or_skip(kind: SolverKind) -> Option<SolverInfo> {
    missing_tools::require_found(kind.binary(), solver_env_var(kind), detect_solver(kind))
}

/// Every detected solver among `kinds` (at least one); when none is installed, panics (fail
/// closed) unless `SAL_ALLOW_MISSING_TOOLS` allows skipping one of them, in which case `None`.
pub fn require_any_solver_or_skip(kinds: &[SolverKind]) -> Option<Vec<SolverInfo>> {
    let found: Vec<SolverInfo> = kinds.iter().copied().filter_map(detect_solver).collect();
    if !found.is_empty() {
        return Some(found);
    }
    let names: Vec<&str> = kinds.iter().map(|k| k.binary()).collect();
    let hints: Vec<&str> = kinds.iter().map(|k| solver_env_var(*k)).collect();
    let allowed = names.iter().any(|n| missing_tools::tool_skip_allowed(n));
    missing_tools::missing_tool_policy(&names.join(" or "), &hints.join(" / "), allowed)
}

pub fn fir_of(src: &str) -> FirModule {
    let module = sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse: {e}"));
    if let Err(e) = sal_core::check_module(&module) {
        panic!("check: {:?}", e.diagnostics);
    }
    lower_module_to_fir(&module, None).expect("fir")
}

pub fn tier0_proved(fir: &FirModule, owner: &str, kind: SiteKind) -> Vec<bool> {
    let t = tier0_module(fir);
    let sites = fir
        .function(owner)
        .map(|f| &f.sites)
        .or_else(|| fir.law(owner).map(|l| &l.sites))
        .expect("owner");
    let set = t.get(owner).expect("tier0 owner");
    sites.iter().filter(|s| s.kind == kind).map(|s| set.contains(&s.id)).collect()
}

pub fn site_id(fir: &FirModule, owner: &str, kind: SiteKind) -> String {
    let sites = fir
        .function(owner)
        .map(|f| &f.sites)
        .or_else(|| fir.law(owner).map(|l| &l.sites))
        .expect("owner");
    format!("{owner}#s{}", sites.iter().find(|s| s.kind == kind).expect("site").id.0)
}

pub fn width_edges(w: IntWidth) -> Vec<Vec<FirVal>> {
    let (min, max) = (w.min_val(), w.max_val());
    let alt = 0x5555_5555_5555_5555_i128 & max;
    [0, 1, -1, 2, min, max, alt, max - alt, min + 1, max - 1]
        .into_iter()
        .filter(|v| w.in_range(*v))
        .map(|v| vec![FirVal::Int(v, w)])
        .collect()
}

pub fn scratch_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_prove_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

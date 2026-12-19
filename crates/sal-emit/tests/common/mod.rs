#![allow(dead_code, unused_imports)]

pub mod matiec;

#[path = "../../../sal-prove/tests/common/missing_tools.rs"]
pub mod missing_tools;

pub mod toolchains;

pub use matiec::{MatiecTool, find_matiec_c_fn, locate_matiec, matiec_preamble, require_matiec};
pub use toolchains::{
    HostToolchains, available_c_compilers, find_host_tool, find_kotlinc, find_rustc,
    find_swiftc, find_wgsl_runner, naga_validate_if_available, output_text, probe_tool, run_cases,
    require_kotlinc, require_node, require_rustc, require_swiftc, require_tool_or_skip, require_wgsl_runner,
    run_checked, run_kotlinc_files, run_node_esm,
};

use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_emit::{EmitError, EmitTarget, emit_module};
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDir(PathBuf);

impl TempDir {
    pub fn new(label: &str) -> Self {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "sal_test_{label}_{}_{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp test dir");
        Self(dir)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn check_sal(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check failed: {e}\n{src}"));
    module
}

// @sace-calls check_sal
pub fn emit_checked(src: &str, target: EmitTarget) -> String {
    emit_module(&check_sal(src), target)
        .unwrap_or_else(|e| panic!("emit {target:?} failed: {e}\n{src}"))
}

// @sace-calls find_host_tool
pub fn node_available() -> bool {
    find_host_tool(None, "node", &["--version"]).is_some()
}

pub fn assert_emit_unsupported(
    module: &Module,
    target: EmitTarget,
    expected_target: &str,
    substr: &str,
) {
    match emit_module(module, target) {
        Ok(out) => panic!("target `{expected_target}` should reject `{substr}`, got:\n{out}"),
        Err(EmitError::Unsupported { target: t, construct }) => {
            assert_eq!(t, expected_target);
            assert!(
                construct.contains(substr),
                "target `{t}`: expected construct containing `{substr}`, got `{construct}`"
            );
        }
    }
}

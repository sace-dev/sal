#![allow(dead_code, clippy::missing_errors_doc, clippy::missing_panics_doc, clippy::must_use_candidate)]

use sal_core::{Module, check_module, parse_module};
use serde_json::Value;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

pub struct TempDir(pub PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn make_temp_dir(prefix: &str) -> TempDir {
    static SEQ: AtomicU64 = AtomicU64::new(0);
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "sal_test_{prefix}_{}_{seq}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    TempDir(dir)
}

pub fn check_sal(source: &str) -> Module {
    let module = parse_module(source).unwrap_or_else(|e| panic!("parse failed: {e}\n{source}"));
    check_module(&module)
        .unwrap_or_else(|e| panic!("check failed: {:?}\n{source}", e.diagnostics));
    module
}

/// `sal-core`'s verdict on a generated program: `Ok`, or its diagnostics joined by newline.
pub fn core_verdict(source: &str) -> Result<(), String> {
    let module = parse_module(source)
        .unwrap_or_else(|error| panic!("generated SAL must parse: {error:?}\n{source}"));
    check_module(&module).map_err(|error| {
        let messages = error.diagnostics.iter().map(|d| d.message.as_str());
        messages.collect::<Vec<_>>().join("\n")
    })
}

/// The Lean batch oracle. On Linux it is Lake-built on first use and must exist; elsewhere a
/// missing executable skips the suite.
#[cfg(unix)]
pub fn lean_oracle(timeout: std::time::Duration) -> Option<sal_burnin::lean_oracle::LeanBatchOracle> {
    match sal_burnin::lean_oracle::LeanBatchOracle::discover_or_build() {
        Ok(oracle) => Some(oracle.with_timeout(timeout)),
        Err(error) => {
            let linux = cfg!(target_os = "linux");
            assert!(!linux, "`lake build sal-lean-oracle` failed in proofs/: {error}");
            eprintln!("SKIP: sal-lean-oracle missing (run `lake build sal-lean-oracle` in proofs/)");
            None
        }
    }
}

pub fn dump_bugs(out_dir: &Path, strip_shrunk: bool) -> String {
    let mut dump = String::new();
    if let Ok(entries) = fs::read_dir(out_dir.join("bugs")) {
        let mut paths: Vec<PathBuf> = entries.flatten().map(|e| e.path()).collect();
        paths.sort();
        for path in paths {
            let report = fs::read_to_string(path.join("report.txt")).unwrap_or_default();
            let body = if strip_shrunk {
                report.split("--- Shrunk Repro ---").next().unwrap_or(&report)
            } else {
                report.as_str()
            };
            let _ = writeln!(dump, "\n=== {} ===\n{body}", path.display());
        }
    }
    dump
}

pub fn read_status_json(out_dir: &Path) -> Value {
    let text = fs::read_to_string(out_dir.join("status.json")).expect("read status.json");
    serde_json::from_str(&text).expect("parse status.json")
}

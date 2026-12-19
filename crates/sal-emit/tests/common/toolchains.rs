#![allow(dead_code)]

use super::{TempDir, node_available};
use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// Host compiler/validator toolchains discovered for cross-target emitter tests.
pub struct HostToolchains {
    pub cc: Option<PathBuf>,
    pub rustc: Option<PathBuf>,
    pub node: Option<PathBuf>,
    pub swiftc: Option<PathBuf>,
    pub naga: Option<PathBuf>,
    pub kotlinc: Option<PathBuf>,
    pub iec2c: Option<PathBuf>,
}

impl HostToolchains {
    // @sace-calls find_host_tool find_swiftc find_kotlinc
    pub fn discover() -> Self {
        Self {
            cc: find_host_tool(None, "cc", &["--version"])
                .or_else(|| find_host_tool(None, "clang", &["--version"])),
            rustc: find_host_tool(Some("RUSTC"), "rustc", &["--version"]),
            node: find_host_tool(None, "node", &["--version"]),
            swiftc: find_swiftc(),
            naga: find_host_tool(Some("SAL_NAGA_BIN"), "naga", &["--version"]),
            kotlinc: find_kotlinc(),
            iec2c: find_host_tool(Some("SAL_IEC2C_BIN"), "iec2c", &["-v"])
                .or_else(|| find_host_tool(Some("SAL_IEC2C_BIN"), "iec2c", &["-h"])),
        }
    }

    /// [`Self::discover`], failing closed (see [`require_tool_or_skip`]) for every verification
    /// tool but the C compiler: a missing one panics unless `SAL_ALLOW_MISSING_TOOLS` allows it.
    // @sace-calls discover
    // @sace-calls require_tool_or_skip
    pub fn discover_required() -> Self {
        let found = Self::discover();
        Self {
            cc: found.cc,
            rustc: require_tool_or_skip("rustc", "RUSTC", found.rustc),
            node: require_tool_or_skip("node", "PATH (`node` has no override variable)", found.node),
            swiftc: require_tool_or_skip("swiftc", "SAL_SWIFTC_BIN", found.swiftc),
            naga: require_tool_or_skip("naga", "SAL_NAGA_BIN", found.naga),
            kotlinc: require_tool_or_skip("kotlinc", "SAL_KOTLINC_BIN", found.kotlinc),
            iec2c: require_tool_or_skip("iec2c", "SAL_IEC2C_BIN", found.iec2c),
        }
    }
}

pub fn probe_tool(cmd: &Path, probe_args: &[&str]) -> bool {
    Command::new(cmd).args(probe_args).output().is_ok_and(|o| o.status.success())
}

// @sace-calls probe_tool
pub fn find_host_tool(env_var: Option<&str>, name: &str, probe_args: &[&str]) -> Option<PathBuf> {
    if let Some(var) = env_var
        && let Ok(raw) = std::env::var(var)
        && !raw.trim().is_empty()
    {
        let p = PathBuf::from(raw.trim());
        if probe_tool(&p, probe_args) {
            return Some(p);
        }
    }
    let mut cands = vec![PathBuf::from(name)];
    if let Ok(home) = std::env::var("HOME") {
        cands.push(PathBuf::from(home).join(".local/bin").join(name));
    }
    cands.push(PathBuf::from("/usr/local/bin").join(name));
    cands.into_iter().find(|cand| probe_tool(cand, probe_args))
}

// @sace-calls find_host_tool
pub fn find_swiftc() -> Option<PathBuf> {
    find_host_tool(Some("SAL_SWIFTC_BIN"), "swiftc", &["--version"])
}

// @sace-calls find_host_tool
pub fn find_kotlinc() -> Option<PathBuf> {
    find_host_tool(Some("SAL_KOTLINC_BIN"), "kotlinc", &["-version"])
}

pub fn find_rustc() -> PathBuf {
    PathBuf::from(std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string()))
}

// @sace-calls find_host_tool
pub fn find_wgsl_runner() -> Option<PathBuf> {
    find_host_tool(Some("SAL_WGSL_RUNNER_BIN"), "sal-wgsl-runner", &["--version"])
}

/// The discovered `tool` binary. When it is missing, panics (fail closed) naming the tool and
/// its override `env_hint`, unless `SAL_ALLOW_MISSING_TOOLS` explicitly allows skipping it, in
/// which case `None` (the caller skips with a `SKIPPED (SAL_ALLOW_MISSING_TOOLS)` note).
pub fn require_tool_or_skip(tool: &str, env_hint: &str, found: Option<PathBuf>) -> Option<PathBuf> {
    super::missing_tools::require_found(tool, env_hint, found)
}

/// `swiftc` (`SAL_SWIFTC_BIN` overrides), failing closed as [`require_tool_or_skip`].
// @sace-calls require_tool_or_skip
// @sace-calls find_swiftc
pub fn require_swiftc() -> Option<PathBuf> {
    require_tool_or_skip("swiftc", "SAL_SWIFTC_BIN", find_swiftc())
}

/// `kotlinc` (`SAL_KOTLINC_BIN` overrides), failing closed as [`require_tool_or_skip`].
// @sace-calls require_tool_or_skip
// @sace-calls find_kotlinc
pub fn require_kotlinc() -> Option<PathBuf> {
    require_tool_or_skip("kotlinc", "SAL_KOTLINC_BIN", find_kotlinc())
}

/// `sal-wgsl-runner` (`SAL_WGSL_RUNNER_BIN` overrides), failing closed as [`require_tool_or_skip`].
// @sace-calls require_tool_or_skip
// @sace-calls find_wgsl_runner
pub fn require_wgsl_runner() -> Option<PathBuf> {
    require_tool_or_skip("sal-wgsl-runner", "SAL_WGSL_RUNNER_BIN", find_wgsl_runner())
}

/// A runnable `rustc` (`RUSTC` overrides), failing closed as [`require_tool_or_skip`].
// @sace-calls require_tool_or_skip
// @sace-calls find_rustc
// @sace-calls probe_tool
pub fn require_rustc() -> Option<PathBuf> {
    let rustc = find_rustc();
    let found = probe_tool(&rustc, &["--version"]).then_some(rustc);
    require_tool_or_skip("rustc", "RUSTC", found)
}

/// Whether `node` runs; `false` only when `SAL_ALLOW_MISSING_TOOLS` allows skipping it,
/// otherwise a missing `node` panics (fail closed).
// @sace-calls node_available
pub fn require_node() -> bool {
    super::missing_tools::require_available("node", "PATH (`node` has no override variable)", node_available())
}

// @sace-calls probe_tool
pub fn available_c_compilers() -> Vec<&'static str> {
    let out: Vec<&'static str> =
        ["cc", "gcc"].into_iter().filter(|c| probe_tool(Path::new(c), &["--version"])).collect();
    assert!(!out.is_empty(), "expected at least one C compiler (`cc` or `gcc`)");
    out
}

pub fn output_text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

// @sace-calls output_text
pub fn run_checked(cmd: &mut Command, what: &str) -> String {
    let out = cmd.output().unwrap_or_else(|e| panic!("spawn {what}: {e}"));
    assert!(out.status.success(), "{what} failed:\n{}", output_text(&out));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub fn run_cases(cmd: &[&OsStr], cases: &[&str]) -> Vec<Result<String, ()>> {
    cases.iter().map(|case| {
        let out = Command::new(cmd[0]).args(&cmd[1..]).arg(case).output().expect("run case");
        out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string()).ok_or(())
    }).collect()
}

// @sace-calls node_available output_text
pub fn run_node_esm(tag: &str, js_module: &str, harness: &str, import_as_m: bool) {
    assert!(node_available(), "node must be installed to execute JS tests");
    let dir = TempDir::new(&format!("emit_js_{tag}"));
    let run_path = if import_as_m {
        let (mod_path, run_path) = (dir.path().join("mod.mjs"), dir.path().join("run.mjs"));
        fs::write(&mod_path, js_module).expect("write mod.mjs");
        fs::write(&run_path, format!("import * as M from './mod.mjs';\n{harness}\n")).expect("write run.mjs");
        let chk = Command::new("node").args(["--check"]).arg(&mod_path).output().expect("spawn node --check");
        assert!(chk.status.success(), "{tag}: node --check failed:\n{}\n--- JS ---\n{js_module}", output_text(&chk));
        run_path
    } else {
        let path = dir.path().join("prog.mjs");
        fs::write(&path, format!("{js_module}\n// --- test harness ---\n{harness}\n")).expect("write prog.mjs");
        path
    };
    let out = Command::new("node").arg(&run_path).output().expect("spawn node");
    assert!(out.status.success(), "{tag}: node failed:\n{}\n--- JS ---\n{js_module}", output_text(&out));
}

pub fn run_kotlinc_files(kotlinc_bin: &Path, files: &[PathBuf], jar_path: &Path) -> Output {
    let mut cmd = Command::new(kotlinc_bin);
    files.iter().for_each(|f| { cmd.arg(f); });
    cmd.arg("-d").arg(jar_path).output().expect("spawn kotlinc")
}

/// Validates `wgsl` with Naga (`SAL_NAGA_BIN`, else `naga` on `PATH` or `~/.local/bin`). A
/// missing Naga fails closed (panics) unless `SAL_ALLOW_MISSING_TOOLS` allows skipping `naga`.
// @sace-calls find_host_tool
// @sace-calls require_tool_or_skip
pub fn naga_validate_if_available(wgsl: &str) {
    let found = find_host_tool(Some("SAL_NAGA_BIN"), "naga", &["--version"]);
    let Some(bin) = require_tool_or_skip("naga", "SAL_NAGA_BIN", found) else { return; };
    let dir = TempDir::new("wgsl_naga");
    let path = dir.path().join("shader.wgsl");
    fs::write(&path, wgsl).expect("write WGSL");
    let out = Command::new(&bin).arg(&path).output().expect("spawn naga");
    assert!(out.status.success(), "naga rejected WGSL:\n{wgsl}\nstderr: {}", String::from_utf8_lossy(&out.stderr));
}

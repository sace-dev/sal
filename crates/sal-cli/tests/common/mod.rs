//! Shared test harness helpers for `sal-cli` integration tests: RAII temp directories,
//! `sal` CLI execution, native C-driver build & link, LLVM IR / MIR inspection, dead-stack
//! secret probes, and host toolchain probes (`cc`, `node`, `lean`; `node` / `lean` fail closed).

#![allow(dead_code)]

use sal_mir::mir::MirStmt;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

// Also loaded by the other shared test module (common or backend_parity) in one binary.
#[allow(clippy::duplicate_mod)]
#[path = "../../../sal-prove/tests/common/missing_tools.rs"]
pub mod missing_tools;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// RAII temporary test directory cleaned up on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    pub fn new(tag: &str) -> Self {
        let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("sal_cli_{tag}_{}_{n}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    pub fn path(&self) -> &Path {
        &self.0
    }

    pub fn write(&self, name: &str, content: &str) -> PathBuf {
        let path = self.0.join(name);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(&path, content).expect("write test file");
        path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Writes `source` into a fresh scratch directory and returns the `.sal` file path.
pub fn write_scratch_sal(tag: &str, source: &str) -> PathBuf {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_cli_src_{tag}_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join(format!("{tag}.sal"));
    fs::write(&path, source).expect("write sal");
    path
}

/// Fresh [`Command`] pointing at the built `sal` CLI binary.
pub fn sal_cmd() -> Command {
    Command::new(env!("CARGO_BIN_EXE_sal"))
}

/// Runs `sal args...` with working directory `dir`.
pub fn sal(dir: &Path, args: &[&str]) -> Output {
    sal_cmd().current_dir(dir).args(args).output().expect("run sal")
}

/// Combined stdout + stderr of a process [`Output`].
pub fn output_text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// Runs `sal args...` and returns `(success, stdout + stderr)`.
pub fn sal_status_text(args: &[&str]) -> (bool, String) {
    let out = sal_cmd().args(args).output().expect("run sal");
    (out.status.success(), output_text(&out))
}

/// Runs `sal args... <src>` with an isolated `SAL_CACHE_KEY_FILE` beside `src`.
pub fn sal_cached_file(args: &[&str], src: &Path) -> (Output, String) {
    let dir = src.parent().expect("parent");
    let out = sal_cmd()
        .args(args)
        .arg(src)
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .output()
        .expect("run sal");
    let text = format!("{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

/// Runtime archive path and native link flags `sal build` reported on stdout (if any).
pub fn runtime_link(stdout: &str) -> Vec<String> {
    let Some(line) = stdout.lines().find(|l| l.contains("runtime archive: `")) else { return Vec::new() };
    let mut args = Vec::new();
    if let Some(path) = line.split('`').nth(1) {
        args.push(path.to_string());
    }
    if let Some(flags) = line.split("link flags: ").nth(1) {
        args.extend(flags.trim_end_matches(')').split_whitespace().map(str::to_string));
    }
    args
}

/// Whether a `cc` C compiler is available on `PATH`.
pub fn cc_available() -> bool {
    Command::new("cc").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Whether `node` is available on `PATH`.
pub fn node_available() -> bool {
    Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Whether a Lean 4 toolchain (`$SAL_LEAN` or `~/.elan/bin/lean`) is available.
pub fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

/// Fail closed on a missing external `tool`: `true` when `available`; otherwise panics naming
/// the tool and its override `env_hint`, unless `SAL_ALLOW_MISSING_TOOLS` explicitly allows
/// skipping it, in which case `false` (with a `SKIPPED (SAL_ALLOW_MISSING_TOOLS)` note).
pub fn require_tool(tool: &str, env_hint: &str, available: bool) -> bool {
    missing_tools::require_available(tool, env_hint, available)
}

/// [`lean_available`], failing closed as [`require_tool`].
// @sace-calls require_tool
// @sace-calls lean_available
pub fn require_lean_toolchain() -> bool {
    require_tool("lean", "SAL_LEAN (or elan's ~/.elan/bin/lean)", lean_available())
}

/// [`node_available`], failing closed as [`require_tool`].
// @sace-calls require_tool
// @sace-calls node_available
pub fn require_node_on_path() -> bool {
    require_tool("node", "PATH (`node` has no override variable)", node_available())
}

/// Builds `src` with `sal build --target native [--release]` and links it with `harness_c`
/// and the staged `libsal_rt.a`.
pub fn build_and_link_c(dir: &Path, stem: &str, src: &Path, harness_c: &str, release: bool) -> PathBuf {
    let obj = dir.join(format!("{stem}.o"));
    let mut cmd = sal_cmd();
    cmd.current_dir(dir).args(["build", "--target", "native"]);
    if release {
        cmd.arg("--release");
    }
    let out = cmd.arg(src).arg("-o").arg(&obj).output().expect("sal build");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "sal build: {}{text}", String::from_utf8_lossy(&out.stderr));
    let flags = text.split_once("(link flags: ").and_then(|(_, rest)| rest.split_once(')')).map_or("", |(f, _)| f);
    let (main_c, exe) = (dir.join("main.c"), dir.join(stem));
    fs::write(&main_c, harness_c).expect("write driver");
    let link = Command::new("cc")
        .arg(&main_c)
        .arg(&obj)
        .arg(dir.join("libsal_rt.a"))
        .args(flags.split_whitespace())
        .arg("-lpthread")
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("cc");
    assert!(link.status.success(), "link: {}", String::from_utf8_lossy(&link.stderr));
    exe
}

/// Every `define` of `name` (quoted or unquoted, plus its `.sal.body.` twin) in LLVM IR text.
pub fn extract_ir_fn(ir: &str, name: &str) -> String {
    let heads = [
        format!("@\"{name}\"("),
        format!("@{name}("),
        format!("@\".sal.body.{name}\"("),
        format!("@.sal.body.{name}("),
    ];
    let bodies: Vec<&str> = ir
        .split("\ndefine ")
        .skip(1)
        .filter(|d| d.lines().next().is_some_and(|l| heads.iter().any(|h| l.contains(h.as_str()))))
        .map(|d| d.split("\n}").next().unwrap_or(d))
        .collect();
    assert!(!bodies.is_empty(), "no `{name}` in IR");
    bodies.join("\n")
}

/// Collects every statement of `body`, recursing into nested blocks in execution order.
pub fn walk_mir_stmts<'m>(body: &'m [MirStmt], out: &mut Vec<&'m MirStmt>) {
    for s in body {
        out.push(s);
        match s {
            MirStmt::If { then_body, else_body, .. } => {
                walk_mir_stmts(then_body, out);
                walk_mir_stmts(else_body, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => walk_mir_stmts(body, out),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| walk_mir_stmts(&a.body, out)),
            _ => {}
        }
    }
}

/// Builds a C `main` that runs each `(label, call)` from a fresh zeroed stack and prints
/// `label result stack_run slots_run`: the longest run of `key` bytes left on the dead stack
/// and in the static `slots` buffer.
pub fn dead_stack_probe_c(key: i64, externs: &[&str], probes: &[(&str, &str)]) -> String {
    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\nunsigned char slots[256];\n");
    for e in externs {
        let _ = writeln!(c, "extern int64_t {e};");
    }
    c.push_str("__attribute__((noinline)) static void prefault(void) {\n  volatile unsigned char big[65536];\n  for (int i = 0; i < 65536; i++) big[i] = 0;\n}\n");
    let _ = write!(c, "static int run_of(const volatile unsigned char *p, long n) {{\n  int run = 0, best = 0;\n  for (long i = 0; i < n; i++) {{\n    if (p[i] == {key}) {{ run++; if (run > best) best = run; }} else run = 0;\n  }}\n  return best;\n}}\n");
    c.push_str("__attribute__((noinline)) static int scan(void) {\n  volatile unsigned char here = 0;\n  return run_of(&here - 49152, 49152);\n}\n");
    for (i, (_, call)) in probes.iter().enumerate() {
        let _ = writeln!(c, "__attribute__((noinline)) static int64_t call_{i}(void) {{\n  volatile unsigned char pad[4096];\n  pad[0] = 0;\n  return {call};\n}}");
    }
    c.push_str("int main(void) {\n");
    for (i, (label, _)) in probes.iter().enumerate() {
        let _ = writeln!(c, "  {{ prefault(); long long r = (long long)call_{i}(); int s = scan(); printf(\"{label} %lld %d %d\\n\", r, s, run_of(slots, 256)); }}");
    }
    c.push_str("  return 0;\n}\n");
    c
}

/// Runs `sal args...` with an isolated per-test `SAL_CACHE_KEY_FILE` in `dir`.
pub fn sal_with_cache_key(dir: &Path, args: &[&str]) -> Output {
    sal_cmd().args(args).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal")
}

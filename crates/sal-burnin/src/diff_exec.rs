//! External execution helpers for WASM 1.0 (Node), compilers, and AOT native binaries (`cc` + `libsal_rt.a`).

use crate::telemetry::{TargetCounter, TelemetrySink, record_target_exec};
use sal_codegen::aot::build_runtime_staticlib;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::io::{Read, Write as _};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{OnceLock, mpsc};
use std::thread;
use std::time::{Duration, Instant};

#[path = "diff_aot_parity.rs"]
mod diff_aot_parity;

pub use diff_aot_parity::verify_aot_i64_with_rt_binary;
pub(crate) use diff_aot_parity::verify_aot_i64_with_rt_args;
#[cfg(unix)]
pub(crate) use diff_aot_parity::verify_aot_trap;

pub const SUBPROCESS_TIMEOUT: Duration = Duration::from_secs(15);
pub const JVM_COMPILE_TIMEOUT: Duration = Duration::from_secs(30);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StToolKind { Iec2c, Plc }

static SCRATCH_SEQ: AtomicU64 = AtomicU64::new(0);
static HAS_GNU_TIMEOUT: OnceLock<bool> = OnceLock::new();
static HAS_NODE: OnceLock<bool> = OnceLock::new();
static HAS_CC: OnceLock<bool> = OnceLock::new();
static HAS_RUSTC: OnceLock<bool> = OnceLock::new();
static SWIFTC_BIN: OnceLock<Option<PathBuf>> = OnceLock::new();
static NAGA_BIN: OnceLock<Option<PathBuf>> = OnceLock::new();
static WGSL_RUNNER_BIN: OnceLock<Option<PathBuf>> = OnceLock::new();
static KOTLIN_BINS: OnceLock<Option<(PathBuf, PathBuf)>> = OnceLock::new();
static ST_TOOL: OnceLock<Option<(StToolKind, PathBuf)>> = OnceLock::new();

#[derive(Debug, Clone)]
pub struct AotVerifyError { pub sig: &'static str, pub detail: String }

fn aot_err(sig: &'static str, detail: impl Into<String>) -> AotVerifyError {
    AotVerifyError { sig, detail: detail.into() }
}

pub(crate) struct TempDirGuard(pub(crate) PathBuf);

impl Drop for TempDirGuard { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

pub(crate) fn new_scratch_dir(tag: &str) -> Result<TempDirGuard, String> {
    let seq = SCRATCH_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_burnin_{tag}_{}_{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).map_err(|e| format!("create temp dir `{}`: {e}", dir.display()))?;
    Ok(TempDirGuard(dir))
}

fn read_pipe<R: Read>(pipe: Option<R>) -> Vec<u8> {
    let mut buf = Vec::new();
    if let Some(mut r) = pipe { let _ = r.read_to_end(&mut buf); }
    buf
}

pub fn wait_with_timeout(mut child: Child, timeout: Duration, label: &str) -> Result<Output, String> {
    let pid = child.id();
    let (stdout_pipe, stderr_pipe) = (child.stdout.take(), child.stderr.take());
    let (out_tx, out_rx) = mpsc::channel();
    thread::spawn(move || { let _ = out_tx.send(read_pipe(stdout_pipe)); });
    let (err_tx, err_rx) = mpsc::channel();
    thread::spawn(move || { let _ = err_tx.send(read_pipe(stderr_pipe)); });
    let reap_tree = || {
        if cfg!(unix) && pid > 1 {
            let _ = Command::new("sh")
                .args(["-c", "reap() { for c in $(pgrep -P \"$1\" 2>/dev/null); do reap \"$c\"; done; kill -KILL \"$1\" 2>/dev/null || true; }; reap \"$1\"; kill -KILL -\"$1\" 2>/dev/null || true", "_", &pid.to_string()])
                .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status();
        }
    };
    let deadline = Instant::now() + timeout;
    let status = loop {
        match child.try_wait() {
            Ok(Some(st)) => break st,
            Ok(None) if Instant::now() < deadline => thread::sleep(Duration::from_millis(5)),
            Ok(None) => {
                reap_tree();
                let _ = (child.kill(), child.wait());
                return Err(format!("{label} timed out after {}ms", timeout.as_millis()));
            }
            Err(e) => {
                reap_tree();
                let _ = (child.kill(), child.wait());
                return Err(format!("wait {label}: {e}"));
            }
        }
    };
    let drain = |rx: &mpsc::Receiver<Vec<u8>>, which: &str| -> Result<Vec<u8>, String> {
        match rx.try_recv() {
            Ok(b) => return Ok(b),
            Err(mpsc::TryRecvError::Disconnected) => return Ok(Vec::new()),
            Err(mpsc::TryRecvError::Empty) => {}
        }
        let Some(rem) = deadline.checked_duration_since(Instant::now()) else {
            reap_tree();
            return Err(format!("{label} timed out after {}ms waiting for {which} EOF", timeout.as_millis()));
        };
        match rx.recv_timeout(rem) {
            Ok(b) => Ok(b),
            Err(mpsc::RecvTimeoutError::Disconnected) => Ok(Vec::new()),
            Err(mpsc::RecvTimeoutError::Timeout) => {
                reap_tree();
                Err(format!("{label} timed out after {}ms waiting for {which} EOF", timeout.as_millis()))
            }
        }
    };
    let stdout = drain(&out_rx, "stdout")?;
    let stderr = drain(&err_rx, "stderr")?;
    Ok(Output { status, stdout, stderr })
}

pub fn run_cmd_with_timeout(
    cmd: &mut Command, stdin_bytes: Option<&[u8]>, timeout: Duration, label: &str,
) -> Result<Output, String> {
    let use_timeout = *HAS_GNU_TIMEOUT.get_or_init(|| {
        cfg!(unix) && Command::new("timeout").arg("--version").stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::null())
            .output().is_ok_and(|o| o.status.success() && String::from_utf8_lossy(&o.stdout).contains("GNU coreutils"))
    });
    let kill_pgid = |pgid: u32| {
        if cfg!(unix) && pgid > 1 {
            let _ = Command::new("sh").args(["-c", "kill -KILL -\"$1\" 2>/dev/null || true", "_", &pgid.to_string()])
                .stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null()).status();
        }
    };
    if !use_timeout {
        cmd.stdout(Stdio::piped()).stderr(Stdio::piped()).stdin(if stdin_bytes.is_some() { Stdio::piped() } else { Stdio::null() });
    }
    let mut attempts = 0u32;
    loop {
        let mut child = {
            let spawn_res = if use_timeout {
                let mut w = Command::new("timeout");
                w.arg("--kill-after=1").arg("--").arg(format!("{:.3}s", timeout.as_secs_f64().max(0.001)))
                    .arg(cmd.get_program()).args(cmd.get_args()).stdout(Stdio::piped()).stderr(Stdio::piped())
                    .stdin(if stdin_bytes.is_some() { Stdio::piped() } else { Stdio::null() });
                if let Some(dir) = cmd.get_current_dir() { w.current_dir(dir); }
                for (k, v) in cmd.get_envs() {
                    if let Some(val) = v { w.env(k, val); } else { w.env_remove(k); }
                }
                w.spawn()
            } else { cmd.spawn() };
            match spawn_res {
                Ok(c) => c,
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy && attempts < 10 => {
                    attempts += 1; thread::sleep(Duration::from_millis(5)); continue;
                }
                Err(e) => return Err(format!("spawn {label}: {e}")),
            }
        };
        let pgid = child.id();
        let deadline = Instant::now() + timeout;
        if let Some(bytes) = stdin_bytes && let Some(mut stdin) = child.stdin.take() {
            let owned = bytes.to_vec();
            thread::spawn(move || { let _ = stdin.write_all(&owned); drop(stdin); });
        }
        let out = match wait_with_timeout(child, timeout, label) {
            Ok(o) => o,
            Err(e) => { if use_timeout { kill_pgid(pgid); } return Err(e); }
        };
        if use_timeout && (out.status.code() == Some(124) || (out.status.code() == Some(137) && Instant::now() >= deadline)) {
            kill_pgid(pgid);
            return Err(format!("{label} timed out after {}ms", timeout.as_millis()));
        }
        if use_timeout && matches!(out.status.code(), Some(126 | 127)) && out.stderr.starts_with(b"timeout: failed to run command") {
            let msg = String::from_utf8_lossy(&out.stderr);
            if out.status.code() == Some(126) && msg.contains("Text file busy") && attempts < 10 {
                attempts += 1; thread::sleep(Duration::from_millis(5)); continue;
            }
            return Err(format!("spawn {label}: {}", msg.trim()));
        }
        return Ok(out);
    }
}

fn probe_tool_args(cmd: &Path, args: &[&str], timeout: Duration) -> bool {
    let mut c = Command::new(cmd);
    c.args(args);
    let label = cmd.to_string_lossy();
    run_cmd_with_timeout(&mut c, None, timeout, &label).is_ok_and(|o| o.status.success())
}

fn probe_tool(cmd: &str, arg: &str) -> bool {
    probe_tool_args(Path::new(cmd), &[arg], Duration::from_secs(5))
}

fn home_local_cands(name: &str) -> Vec<PathBuf> {
    let mut cands = vec![PathBuf::from(name)];
    if let Ok(home) = std::env::var("HOME") {
        cands.push(PathBuf::from(home).join(".local/bin").join(name));
    }
    cands
}

fn resolve_env_tool(env_var: &str, defaults: &[PathBuf], probe_args: &[&str], timeout: Duration) -> Option<PathBuf> {
    if let Ok(raw) = std::env::var(env_var) {
        let trimmed = raw.trim();
        if trimmed.is_empty() { return None; }
        let path = PathBuf::from(trimmed);
        return probe_tool_args(&path, probe_args, timeout).then_some(path);
    }
    defaults.iter().find(|cand| probe_tool_args(cand, probe_args, timeout)).cloned()
}

#[must_use] pub fn node_available() -> bool { *HAS_NODE.get_or_init(|| probe_tool("node", "--version")) }
#[must_use] pub fn cc_available() -> bool { *HAS_CC.get_or_init(|| probe_tool("cc", "--version")) }
#[must_use] pub fn rustc_available() -> bool { *HAS_RUSTC.get_or_init(|| probe_tool("rustc", "--version")) }

#[must_use]
pub fn swiftc_bin() -> Option<&'static Path> {
    SWIFTC_BIN.get_or_init(|| resolve_env_tool("SAL_SWIFTC_BIN", &home_local_cands("swiftc"), &["--version"], Duration::from_secs(5))).as_deref()
}

#[must_use] pub fn swiftc_available() -> bool { swiftc_bin().is_some() }

#[must_use]
pub fn naga_bin() -> Option<&'static Path> {
    NAGA_BIN.get_or_init(|| resolve_env_tool("SAL_NAGA_BIN", &home_local_cands("naga"), &["--version"], Duration::from_secs(5))).as_deref()
}

#[must_use] pub fn naga_available() -> bool { naga_bin().is_some() }

#[must_use]
pub fn wgsl_runner_bin() -> Option<&'static Path> {
    WGSL_RUNNER_BIN.get_or_init(|| {
        resolve_env_tool("SAL_WGSL_RUNNER_BIN", &home_local_cands("sal-wgsl-runner"), &["--version"], Duration::from_secs(5))
    }).as_deref()
}

#[must_use] pub fn wgsl_runner_available() -> bool { wgsl_runner_bin().is_some() }

#[must_use]
pub fn kotlin_bins() -> Option<(&'static Path, &'static Path)> {
    KOTLIN_BINS.get_or_init(|| {
        let kotlinc = resolve_env_tool("SAL_KOTLINC_BIN", &[PathBuf::from("kotlinc")], &["-version"], Duration::from_secs(10))?;
        let java = resolve_env_tool("SAL_JAVA_BIN", &[PathBuf::from("java")], &["-version"], Duration::from_secs(5))?;
        Some((kotlinc, java))
    }).as_ref().map(|(k, j)| (k.as_path(), j.as_path()))
}

#[must_use] pub fn kotlin_available() -> bool { kotlin_bins().is_some() }

#[must_use]
pub fn st_validator_tool() -> Option<(StToolKind, &'static Path)> {
    ST_TOOL.get_or_init(|| {
        let t = Duration::from_secs(5);
        if let Ok(raw) = std::env::var("SAL_IEC2C_BIN") {
            let trimmed = raw.trim();
            if trimmed.is_empty() { return None; }
            let p = PathBuf::from(trimmed);
            let ok = probe_tool_args(&p, &["-v"], t) || probe_tool_args(&p, &["--version"], t);
            return ok.then_some((StToolKind::Iec2c, p));
        }
        for iec in home_local_cands("iec2c") {
            if probe_tool_args(&iec, &["-v"], t) || probe_tool_args(&iec, &["-h"], t) {
                return Some((StToolKind::Iec2c, iec));
            }
        }
        let plc = PathBuf::from("plc");
        probe_tool_args(&plc, &["--version"], t).then_some((StToolKind::Plc, plc))
    }).as_ref().map(|(k, p)| (*k, p.as_path()))
}

#[must_use] pub fn st_validator_available() -> bool { st_validator_tool().is_some() }

/// Lazily built, auto-cleaned per-worker `libsal_rt.a` cache for fast AOT `Decimal128` linking.
pub struct AotRtCache { _dir: Option<TempDirGuard>, archive: Option<PathBuf>, flags: Vec<String> }

impl AotRtCache {
    #[must_use] pub const fn new() -> Self { Self { _dir: None, archive: None, flags: Vec::new() } }
}

impl Default for AotRtCache { fn default() -> Self { Self::new() } }

fn ensure_rt_archive(rt_cache: &mut AotRtCache) -> Result<(&Path, &[String]), AotVerifyError> {
    if rt_cache.archive.is_none() {
        let dir = new_scratch_dir("aot_rt").map_err(|e| aot_err("aot_rt_scratch_fail", e))?;
        let archive = dir.0.join("libsal_rt.a");
        let flags = build_runtime_staticlib(&archive)
            .map_err(|e| aot_err("aot_rt_build_fail", format!("build AOT runtime staticlib: {e}")))?;
        rt_cache._dir = Some(dir);
        rt_cache.archive = Some(archive);
        rt_cache.flags = flags;
    }
    let Some(rt_lib) = rt_cache.archive.as_deref() else {
        return Err(aot_err("aot_rt_build_fail", "AOT runtime archive unavailable"));
    };
    Ok((rt_lib, &rt_cache.flags))
}

fn spawn_node_script(script: &str, stdin_payload: &str) -> Result<String, String> {
    let mut cmd = Command::new("node");
    cmd.arg("-e").arg(script);
    let out = run_cmd_with_timeout(&mut cmd, Some(stdin_payload.as_bytes()), SUBPROCESS_TIMEOUT, "node")?;
    if !out.status.success() {
        return Err(format!("node exited {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim()));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

fn run_wasm_batch<T>(
    modules: &[(&str, &str, &[u8])],
    preamble: &str,
    eval_js: &str,
    kind: &str,
    parse: fn(&str) -> Result<T, std::num::ParseIntError>,
) -> Result<BTreeMap<String, Option<T>>, String> {
    let mut payload = String::new();
    for (name, fn_name, bytes) in modules {
        if !bytes.starts_with(b"\0asm\x01\0\0\0") { return Err(format!("{name}: invalid WASM 1.0 magic header")); }
        let _ = write!(payload, "{name}:{fn_name}:");
        for byte in *bytes { let _ = write!(payload, "{byte:02x}"); }
        payload.push('\n');
    }
    let script = format!(
        "const fs = require('fs');\nconst lines = fs.readFileSync(0, 'utf8').trim().split('\\n').filter(Boolean);\n{preamble}(async () => {{\n  const out = [];\n  for (const line of lines) {{\n    const [name, fnName, hex] = line.split(':');\n    const {{ instance }} = await WebAssembly.instantiate(Uint8Array.from(Buffer.from(hex, 'hex')), {{}});\n    try {{ {eval_js} }}\n    catch (e) {{ if (e instanceof WebAssembly.RuntimeError) out.push(name + '=trap'); else throw e; }}\n  }}\n  process.stdout.write(out.join('\\n') + '\\n');\n}})().catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let stdout = spawn_node_script(&script, &payload)?;
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        let Some((name, val)) = line.split_once('=') else { continue };
        let parsed = if let Some(num) = val.strip_prefix("ok:") {
            Some(parse(num).map_err(|e| format!("{name}: parse {kind} `{num}`: {e}"))?)
        } else if val == "trap" { None } else {
            return Err(format!("{name}: unexpected WASM {kind} result `{val}`"));
        };
        results.insert(name.to_string(), parsed);
    }
    record_target_exec(TargetCounter::Wasm, u64::try_from(results.len()).unwrap_or(0), TelemetrySink::Global);
    Ok(results)
}

/// Execute a batch of WASM 1.0 modules exporting `() -> i64` via Node (`None` = trap).
pub fn run_wasm_i64_batch(modules: &[(&str, &str, &[u8])]) -> Result<BTreeMap<String, Option<i64>>, String> {
    run_wasm_batch(
        modules,
        "",
        "out.push(name + '=ok:' + instance.exports[fnName]().toString());",
        "i64",
        str::parse::<i64>,
    )
}

/// Execute a batch of WASM 1.0 modules exporting `() -> f64`, returning exact IEEE-754 bit patterns.
pub fn run_wasm_f64_batch(modules: &[(&str, &str, &[u8])]) -> Result<BTreeMap<String, Option<u64>>, String> {
    run_wasm_batch(
        modules,
        "const f64 = new Float64Array(1); const u64 = new BigUint64Array(f64.buffer);\n",
        "f64[0] = Number(instance.exports[fnName]()); out.push(name + '=ok:' + u64[0].toString());",
        "f64 bits",
        str::parse::<u64>,
    )
}

fn check_aot_prerequisites(obj_bytes: &[u8]) -> Result<(), AotVerifyError> {
    if obj_bytes.len() < 16 { return Err(aot_err("aot_bad_obj_header", format!("AOT object too small: {} bytes", obj_bytes.len()))); }
    if cfg!(target_os = "linux") && &obj_bytes[..4] != b"\x7fELF" { return Err(aot_err("aot_bad_obj_header", "AOT object missing ELF magic")); }
    if cfg!(target_os = "macos") && obj_bytes[..4] != [0xcf, 0xfa, 0xed, 0xfe] { return Err(aot_err("aot_bad_obj_header", "AOT object missing 64-bit Mach-O magic")); }
    if !cc_available() { return Err(aot_err("aot_missing_cc", "C compiler `cc` not found on PATH; cannot link or execute AOT native binary")); }
    Ok(())
}

fn exec_aot_stdout(exe_path: &Path, label: &str) -> Result<String, AotVerifyError> {
    let mut cmd = Command::new(exe_path);
    let out = run_cmd_with_timeout(&mut cmd, None, SUBPROCESS_TIMEOUT, label).map_err(|e| {
        aot_err(if e.contains("timed out") { "aot_exec_timeout" } else { "aot_exec_fail" }, e)
    })?;
    if !out.status.success() {
        return Err(aot_err("aot_exec_nonzero", format!("{label} exited {}: {}", out.status, String::from_utf8_lossy(&out.stderr).trim())));
    }
    Ok(String::from_utf8_lossy(&out.stdout).into_owned())
}

/// Link and execute an AOT object exporting `entry() -> i64`; fails honestly if `cc` is absent.
// @sace-calls link_and_run_aot_nums
pub fn verify_aot_i64_binary(obj_bytes: &[u8], expected: i64, tag: &str) -> Result<(), AotVerifyError> {
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t entry(void);\nint main(void) { printf(\"%lld\", (long long)entry()); return 0; }\n";
    let nums = diff_aot_parity::link_and_run_aot_nums(obj_bytes, c_main, None, tag, "aot_binary", 1, ("aot_link_fail", "aot_stdout_parse"))?;
    if nums[0] != expected { return Err(aot_err("aot_output_mismatch", format!("AOT output mismatch: got {}, expected {expected}", nums[0]))); }
    Ok(())
}

/// Link and execute a `DecimalCase` AOT object with `libsal_rt.a`, verifying parity and zero leaks.
// @sace-calls link_and_run_aot_nums
pub fn verify_aot_decimal_binary(
    obj_bytes: &[u8], expected_m: i64, expected_s: i64, expected_lt: i64, rt_cache: &mut AotRtCache, tag: &str,
) -> Result<(), AotVerifyError> {
    let c_main = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t evalMantissa(void); extern int64_t evalScale(void); extern int64_t evalEq(void); extern int64_t evalLt(void); extern int64_t sal_rt_live_allocations(void);\nint main(void) { printf(\"%lld %lld %lld %lld %lld\", (long long)evalMantissa(), (long long)evalScale(), (long long)evalEq(), (long long)evalLt(), (long long)sal_rt_live_allocations()); return 0; }\n";
    let nums = diff_aot_parity::link_and_run_aot_nums(
        obj_bytes, c_main, Some(rt_cache), tag, "aot_decimal_binary", 5,
        ("aot_decimal_link_fail", "aot_decimal_stdout_parse"),
    )?;
    if nums[0] != expected_m || nums[1] != expected_s || nums[2] != 1 || nums[3] != expected_lt {
        return Err(aot_err("aot_decimal_mismatch", format!(
            "AOT decimal mismatch: expected ({expected_m}, {expected_s}, 1, {expected_lt}), got ({}, {}, {}, {})",
            nums[0], nums[1], nums[2], nums[3]
        )));
    }
    if nums[4] != 0 { return Err(aot_err("aot_decimal_leak", format!("AOT decimal leaked {} allocations", nums[4]))); }
    Ok(())
}

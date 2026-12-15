//! Target toolchain validator runners (`C11`, `Rust`, `Swift`, `Kotlin`, `ST`, `WGSL`).

use crate::diff_exec::{StToolKind, TempDirGuard, cc_available, new_scratch_dir, run_cmd_with_timeout};
use crate::telemetry::{TargetCounter, Telemetry, TelemetrySink, record_target_exec};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::Duration;

#[path = "diff_wgsl_tools.rs"]
mod diff_wgsl_tools;

pub(super) use diff_wgsl_tools::{execute_wgsl_exec, run_wgsl, validate_wgsl_exec};
pub use diff_wgsl_tools::{execute_wgsl_with_tool, validate_wgsl_with_tool};

#[derive(Clone, Copy)]
pub(crate) enum ExecutionCheck {
    Value(i64),
    Trap,
}

pub(super) struct NativeSpec<'a> {
    pub(super) file_name: &'a str,
    pub(super) compiler: &'a Path,
    pub(super) flags: &'a [&'a str],
    pub(super) lang: &'a str,
    pub(super) sig_prefix: &'a str,
    pub(super) timeout: Duration,
}

impl<'a> NativeSpec<'a> {
    pub(super) fn c11(timeout: Duration) -> Self {
        Self { file_name: "emitted.c", compiler: Path::new("cc"), flags: &["-std=c11", "-Wall", "-Wextra", "-Werror"], lang: "C11", sig_prefix: "emit_c", timeout }
    }
    pub(super) fn rust(timeout: Duration) -> Self {
        Self { file_name: "emitted.rs", compiler: Path::new("rustc"), flags: &["--edition", "2024"], lang: "Rust", sig_prefix: "emit_rust", timeout }
    }
    pub(super) fn swift(compiler: &'a Path, timeout: Duration) -> Self {
        Self { file_name: "emitted.swift", compiler, flags: &[], lang: "Swift", sig_prefix: "emit_swift", timeout }
    }
}

#[derive(Clone, Copy)]
struct ExecCtx<'a>(&'a str, &'a str, Duration);

pub(super) fn wrap_c_entry(code: &str, arg: &str) -> String {
    format!("{code}\n#include <stdio.h>\nint main(void) {{ printf(\"%lld\", (long long)entry({arg})); return 0; }}\n")
}

pub(super) fn wrap_rust_entry(code: &str, arg: &str) -> String {
    format!("#![allow(non_snake_case, unused)]\n{code}\nfn main() {{ print!(\"{{}}\", entry({arg})); }}\n")
}

pub(super) fn wrap_swift_entry(code: &str, arg: &str) -> String {
    format!("{code}\nprint(entry({arg}))\n")
}

pub(super) fn wrap_kotlin_entry(code: &str, arg: &str) -> String {
    format!("{code}\nfun main() {{ println(entry({arg})) }}\n")
}

fn telemetry_sink(telemetry: Option<&Telemetry>) -> TelemetrySink<'_> {
    telemetry.map_or(TelemetrySink::None, TelemetrySink::Direct)
}

fn stderr_or_stdout(out: &Output) -> String {
    let err = String::from_utf8_lossy(&out.stderr);
    let trimmed = err.trim();
    if !trimmed.is_empty() { return trimmed.to_string(); }
    String::from_utf8_lossy(&out.stdout).trim().to_string()
}

pub(super) fn run_tool_cmd(
    cmd: &mut Command, stdin: Option<&[u8]>, timeout: Duration, label: &str, timeout_sig: &str, spawn_sig: &str,
) -> Result<Output, (String, String)> {
    run_cmd_with_timeout(cmd, stdin, timeout, label).map_err(|e| {
        let sig = if e.contains("timed out") { timeout_sig } else { spawn_sig };
        (sig.to_string(), e)
    })
}

fn write_scratch_source(
    tag: &str, file_name: &str, content: &str, io_sig: &str, lang: &str,
) -> Result<(TempDirGuard, PathBuf), (String, String)> {
    let tmp = new_scratch_dir(tag).map_err(|e| (io_sig.to_string(), e))?;
    let src_path = tmp.0.join(file_name);
    fs::write(&src_path, content.as_bytes()).map_err(|e| (io_sig.to_string(), format!("write {lang} file: {e}")))?;
    Ok((tmp, src_path))
}

// @sace-calls run_tool_cmd
// @sace-calls check_process
fn run_compile_and_exec(
    compile_cmd: &mut Command, compile_label: &str, run_cmd: &mut Command, run_label: &str,
    expected: ExecutionCheck, ctx: ExecCtx<'_>,
) -> Result<(), (String, String)> {
    let ExecCtx(sig_prefix, lang, timeout) = ctx;
    let compile = run_tool_cmd(
        compile_cmd, None, timeout, compile_label,
        &format!("{sig_prefix}_compile_timeout"), &format!("{sig_prefix}_compile_spawn"),
    )?;
    if !compile.status.success() {
        return Err((format!("{sig_prefix}_compile"), format!("{compile_label} failed on emitted {lang}: {}", stderr_or_stdout(&compile))));
    }
    let run = run_tool_cmd(
        run_cmd, None, timeout, run_label,
        &format!("{sig_prefix}_run_timeout"), &format!("{sig_prefix}_run_spawn"),
    )?;
    check_process(&run, expected, sig_prefix, lang)
}

// @sace-calls write_scratch_source
// @sace-calls run_compile_and_exec
pub(super) fn compile_native_check(
    full_src: &str, expected: ExecutionCheck, tag: &str, spec: &NativeSpec<'_>,
) -> Result<(), (String, String)> {
    let io_sig = format!("{}_io", spec.sig_prefix);
    let (tmp, src_path) = write_scratch_source(tag, spec.file_name, full_src, &io_sig, spec.lang)?;
    let exe_path = tmp.0.join("emitted_bin");
    let mut compile_cmd = Command::new(spec.compiler);
    compile_cmd.args(spec.flags).arg(&src_path).arg("-o").arg(&exe_path);
    let mut run_cmd = Command::new(&exe_path);
    let label = spec.compiler.to_string_lossy();
    run_compile_and_exec(&mut compile_cmd, &label, &mut run_cmd, spec.lang, expected, ExecCtx(spec.sig_prefix, spec.lang, spec.timeout))
}

pub(super) fn check_process(
    run: &Output, expected: ExecutionCheck, sig_prefix: &str, lang: &str,
) -> Result<(), (String, String)> {
    let text = String::from_utf8_lossy(&run.stdout);
    if matches!(expected, ExecutionCheck::Trap) {
        let stderr = String::from_utf8_lossy(&run.stderr);
        #[cfg(unix)]
        let signal = std::os::unix::process::ExitStatusExt::signal(&run.status);
        #[cfg(not(unix))]
        let signal: Option<i32> = None;
        let trapped = match sig_prefix {
            "emit_c" => signal == Some(6),
            "emit_swift" => matches!(signal, Some(4 | 5)),
            "emit_rust" => run.status.code() == Some(101)
                && (stderr.contains("sal: ") || stderr.contains("index out of bounds")),
            "emit_kotlin" => run.status.code() == Some(1)
                && (stderr.contains("java.lang.ArithmeticException:")
                    || stderr.contains("java.lang.ArrayIndexOutOfBoundsException:")
                    || stderr.contains("java.lang.IndexOutOfBoundsException:")),
            "emit_js" => run.status.code() == Some(1) && stderr.contains("RangeError: SAL "),
            _ => false,
        };
        return if trapped && text.trim().is_empty() {
            Ok(())
        } else {
            Err((format!("{sig_prefix}_fault_mismatch"), format!(
                "{lang} expected a runtime trap, got {} with stdout `{}` and stderr `{}`",
                run.status, text.trim(), stderr.trim()
            )))
        };
    }
    if !run.status.success() {
        return Err((format!("{sig_prefix}_run"), format!("emitted {lang} exited {}: {}", run.status, stderr_or_stdout(run))));
    }
    let got = text.trim().parse::<i64>().map_err(|e| (format!("{sig_prefix}_parse_out"), format!("parse {lang} stdout `{text}`: {e}")))?;
    if let ExecutionCheck::Value(exp) = expected && got != exp {
        return Err((format!("{sig_prefix}_value_mismatch"), format!("{lang} mismatch: got {got}, expected {exp}")));
    }
    Ok(())
}

/// Compile and execute emitted Swift with an explicit `swiftc` binary and optional isolated telemetry.
// @sace-calls telemetry_sink
// @sace-calls wrap_swift_entry
// @sace-calls swift
// @sace-calls compile_native_check
pub fn compile_and_run_swift_with_tool(
    emitted_swift: &str, expected: i64, swiftc_bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    compile_native_check(&wrap_swift_entry(emitted_swift, ""), ExecutionCheck::Value(expected), tag, &NativeSpec::swift(swiftc_bin, timeout))?;
    record_target_exec(TargetCounter::Swift, 1, telemetry_sink(telemetry));
    Ok(())
}

// @sace-calls write_scratch_source
// @sace-calls run_compile_and_exec
pub(super) fn compile_kotlin_check(
    full_kt: &str, expected: ExecutionCheck, kotlinc_bin: &Path, java_bin: &Path, timeout: Duration, tag: &str,
) -> Result<(), (String, String)> {
    let (tmp, src_path) = write_scratch_source(tag, "emitted.kt", full_kt, "emit_kotlin_io", "Kotlin")?;
    let jar_path = tmp.0.join("emitted.jar");
    let mut compile_cmd = Command::new(kotlinc_bin);
    compile_cmd.arg(&src_path).arg("-include-runtime").arg("-d").arg(&jar_path);
    let mut run_cmd = Command::new(java_bin);
    run_cmd.arg("-jar").arg(&jar_path);
    run_compile_and_exec(&mut compile_cmd, "kotlinc", &mut run_cmd, "java", expected, ExecCtx("emit_kotlin", "Kotlin", timeout))
}

/// Compile and execute emitted Kotlin with explicit `kotlinc`/`java` binaries and optional isolated telemetry.
// @sace-calls telemetry_sink
// @sace-calls wrap_kotlin_entry
// @sace-calls compile_kotlin_check
pub fn compile_and_run_kotlin_with_tools(
    kt_code: &str, expected: i64, kotlinc_bin: &Path, java_bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    compile_kotlin_check(&wrap_kotlin_entry(kt_code, ""), ExecutionCheck::Value(expected), kotlinc_bin, java_bin, timeout, tag)?;
    record_target_exec(TargetCounter::Kotlin, 1, telemetry_sink(telemetry));
    Ok(())
}

pub(super) fn find_matiec_lib_dir(bin: &Path) -> Option<PathBuf> {
    if let Ok(raw) = std::env::var("MATIEC_INCLUDE_PATH") {
        let p = PathBuf::from(raw.trim());
        if !raw.trim().is_empty() && p.is_dir() {
            if p.join("ieclib.txt").is_file() { return Some(p); }
            if p.parent().is_some_and(|par| par.join("ieclib.txt").is_file()) {
                return p.parent().map(Path::to_path_buf);
            }
            return Some(p);
        }
    }
    let mut cands = Vec::new();
    if let Some(dir) = bin.parent() {
        cands.push(dir.join("lib"));
        if let Some(root) = dir.parent() {
            cands.push(root.join("lib/matiec"));
            cands.push(root.join("share/matiec/lib"));
        }
    }
    if let Ok(home) = std::env::var("HOME") { cands.push(PathBuf::from(home).join(".local/share/matiec/lib")); }
    cands.extend([PathBuf::from("/usr/share/matiec/lib"), PathBuf::from("/usr/local/share/matiec/lib")]);
    cands.into_iter().find(|d| d.join("ieclib.txt").is_file())
}

fn find_matiec_c_inc_dir(lib_dir: Option<&Path>) -> Option<PathBuf> {
    // A chosen library and its generated C headers must come from the same toolchain.
    if let Some(dir) = lib_dir {
        return [dir.join("C"), dir.to_path_buf()].into_iter().find(|path| path.join("iec_std_lib.h").is_file());
    }
    let mut cands = Vec::new();
    if let Ok(home) = std::env::var("HOME") {
        let base = PathBuf::from(home).join(".local/share/matiec/lib");
        cands.extend([base.join("C"), base]);
    }
    cands.extend([PathBuf::from("/usr/share/matiec/lib/C"), PathBuf::from("/usr/local/share/matiec/lib/C")]);
    cands.into_iter().find(|d| d.join("iec_std_lib.h").is_file())
}

enum StCheck {
    Value(i64),
    Fault(i32),
}

/// Match `matiec` prototypes (which may be static and multiline) or definitions for `entry`.
fn find_matiec_entry(source: &str) -> Option<(&str, bool)> {
    let pointer = |param: &str, ty: &str, name: &str| {
        param.strip_prefix(ty).and_then(|p| p.trim_start().strip_prefix('*'))
            .is_some_and(|p| p.trim().trim_start_matches('_') == name)
    };
    let mut offset = 0;
    source.split_inclusive('\n').find_map(|line| {
        let rest = &source[offset..];
        offset += line.len();
        let declaration = line.trim_start();
        let declaration = declaration.strip_prefix("static ").unwrap_or(declaration);
        let (ty, _) = declaration.split_once(char::is_whitespace)?;
        if !matches!(ty, "LINT" | "DINT") { return None; }
        let after_type = &rest[line.len() - declaration.len() + ty.len()..];
        let (name, params) = after_type.split_once('(')?;
        let name = name.trim();
        let base = name.trim_start_matches('_').split("__").next()?;
        if !base.eq_ignore_ascii_case("entry") || !name.bytes().all(|ch| ch.is_ascii_alphanumeric() || ch == b'_') {
            return None;
        }
        let (params, tail) = params.split_once(')')?;
        if !tail.trim_start().starts_with([';', '{']) { return None; }
        let mut params = params.split(',').map(str::trim);
        if !params.next()?.split_ascii_whitespace().eq(["BOOL", "EN"]) || !pointer(params.next()?, "BOOL", "ENO") {
            return None;
        }
        match (params.next(), params.next(), params.next()) {
            (None | Some("..."), None, None) => Some((name, false)),
            (Some(flag), Some(code), None)
                if pointer(flag, "BOOL", "SAL_FAULT") && pointer(code, "DINT", "SAL_FAULT_CODE") => Some((name, true)),
            _ => None,
        }
    })
}

// @sace-calls find_matiec_entry
// @sace-calls run_tool_cmd
fn compile_and_run_st_c(
    out_dir: &Path, c_inc_dir: &Path, expected: StCheck, timeout: Duration, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    let (pous_c, pous_h) = (out_dir.join("POUS.c"), out_dir.join("POUS.h"));
    let entry_error = |detail| ("emit_st_c_entry".to_string(), detail);
    let pous_c_src = fs::read_to_string(&pous_c).map_err(|e| entry_error(format!("cannot execute ST entry: read POUS.c: {e}")))?;
    let (pous_h_src, pous_include) = match fs::read_to_string(&pous_h) {
        Ok(src) => (src, "#include \"POUS.h\"\n"),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => (String::new(), ""),
        Err(e) => return Err(entry_error(format!("cannot execute ST entry: read POUS.h: {e}"))),
    };
    let (entry, has_fault) = find_matiec_entry(&pous_h_src).or_else(|| find_matiec_entry(&pous_c_src))
        .ok_or_else(|| entry_error("no callable integer entry in matiec POUS.h or POUS.c".to_string()))?;
    if matches!(expected, StCheck::Fault(_)) && !has_fault {
        return Err(entry_error("ST entry is missing fault parameters".to_string()));
    }
    let std_hdr = fs::read_to_string(c_inc_dir.join("iec_std_lib.h")).unwrap_or_default();
    let cur_time = if std_hdr.contains("__CURRENT_TIME") { "TIME __CURRENT_TIME = {0, 0};\n" } else { "" };
    let dbg_var = if pous_c_src.contains("__DEBUG") || pous_h_src.contains("__DEBUG") { "BOOL __DEBUG = 0;\n" } else { "" };
    let (main_c, exe_path) = (out_dir.join("main.c"), out_dir.join("st_runner"));
    let accessor_include = if c_inc_dir.join("accessor.h").is_file() { "#include \"accessor.h\"\n" } else { "" };
    let call = if has_fault {
        format!("BOOL sal_fault = 0;\n    DINT sal_fault_code = 0;\n    long long value = (long long){entry}(1, &sal_eno, &sal_fault, &sal_fault_code);\n    if (sal_fault) {{\n        fprintf(stderr, \"SAL_FAULT=%ld\\n\", (long)sal_fault_code);\n        return 42;\n    }}\n    printf(\"%lld\\n\", value);")
    } else {
        format!("printf(\"%lld\\n\", (long long){entry}(1, &sal_eno));")
    };
    let harness = format!(
        "#include <stddef.h>\n#include <stdint.h>\n#include <stdio.h>\n#include \"iec_std_lib.h\"\n{accessor_include}{pous_include}#include \"POUS.c\"\n{cur_time}{dbg_var}int main(void) {{\n    BOOL sal_eno = 0;\n    {call}\n    return 0;\n}}\n"
    );
    fs::write(&main_c, harness.as_bytes()).map_err(|e| ("emit_st_io".to_string(), format!("write ST C harness: {e}")))?;
    let mut cc = Command::new("cc");
    cc.arg("-Werror=implicit-function-declaration").arg("-I").arg(c_inc_dir).arg("-I").arg(out_dir).arg(&main_c).arg("-o").arg(&exe_path).arg("-lm");
    let compile = run_tool_cmd(&mut cc, None, timeout, "cc_st", "emit_st_c_compile_timeout", "emit_st_c_compile")?;
    if !compile.status.success() {
        return Err(("emit_st_c_compile".to_string(), format!("cc failed on matiec C output: {}", stderr_or_stdout(&compile))));
    }
    let mut run_cmd = Command::new(&exe_path);
    let run = run_tool_cmd(&mut run_cmd, None, timeout, "st_c_bin", "emit_st_run_timeout", "emit_st_run")?;
    let fault = (run.status.code() == Some(42) && run.stdout.is_empty())
        .then(|| String::from_utf8_lossy(&run.stderr))
        .and_then(|text| text.trim().strip_prefix("SAL_FAULT=")?.parse::<i32>().ok());
    match (expected, fault) {
        (StCheck::Fault(code), Some(got)) if code == got => {}
        (StCheck::Fault(code), _) => return Err(("emit_st_fault_mismatch".to_string(),
            format!("expected ST fault {code}, got {}: {}", run.status, stderr_or_stdout(&run)))),
        (StCheck::Value(_), Some(code)) => return Err(("emit_st_fault".to_string(), format!("ST trapped with SAL_FAULT_CODE={code}"))),
        (StCheck::Value(value), None) => check_process(&run, ExecutionCheck::Value(value), "emit_st", "ST C")?,
    }
    record_target_exec(TargetCounter::StExec, 1, sink);
    Ok(())
}

pub(super) fn st_c_include_dir(kind: StToolKind, lib_dir: Option<&Path>) -> Option<PathBuf> {
    if kind != StToolKind::Iec2c || !cc_available() { return None; }
    find_matiec_c_inc_dir(lib_dir)
}

// @sace-calls write_scratch_source
// @sace-calls run_tool_cmd
// @sace-calls st_c_include_dir
fn validate_st(
    st_code: &str, expected: Option<StCheck>, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, sink: TelemetrySink<'_>,
) -> Result<bool, (String, String)> {
    let (tmp, st_path) = write_scratch_source(tag, "emitted.st", st_code, "emit_st_io", "ST")?;
    let out_dir = tmp.0.join("st_out");
    fs::create_dir_all(&out_dir).map_err(|e| ("emit_st_io".to_string(), format!("create ST out dir: {e}")))?;
    let lib_dir = if kind == StToolKind::Iec2c { find_matiec_lib_dir(bin) } else { None };
    let mut cmd = Command::new(bin);
    let label = match kind {
        StToolKind::Iec2c => {
            cmd.args(["-f", "-l", "-p"]);
            if let Some(ref d) = lib_dir { cmd.arg("-I").arg(d); }
            cmd.arg("-T").arg(&out_dir).arg(&st_path);
            "iec2c"
        }
        StToolKind::Plc => {
            cmd.arg("--ir").arg(&st_path).arg("-o").arg(out_dir.join("emitted.ll"));
            "plc"
        }
    };
    let out = run_tool_cmd(&mut cmd, None, timeout, label, "emit_st_compile_timeout", "emit_st_compile_spawn")?;
    if !out.status.success() {
        return Err(("emit_st_compile".to_string(), format!("{label} failed on emitted ST: {}", stderr_or_stdout(&out))));
    }
    record_target_exec(TargetCounter::St, 1, sink);
    let Some(exp) = expected else { return Ok(false); };
    let Some(c_inc_dir) = st_c_include_dir(kind, lib_dir.as_deref()) else { return Ok(false); };
    compile_and_run_st_c(&out_dir, &c_inc_dir, exp, timeout, sink)?;
    Ok(true)
}

pub(super) fn validate_st_maybe_run(
    st_code: &str, expected: Option<i64>, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, sink: TelemetrySink<'_>,
) -> Result<(), (String, String)> {
    validate_st(st_code, expected.map(StCheck::Value), kind, bin, timeout, tag, sink).map(|_| ())
}

impl StToolKind {
    pub(crate) fn validate_st_fault(
        self, st_code: &str, code: i32, bin: &Path, timeout: Duration,
    ) -> Result<bool, (String, String)> {
        validate_st(st_code, Some(StCheck::Fault(code)), self, bin, timeout, "fault_st", TelemetrySink::None)
    }
}

/// Validate emitted IEC 61131-3 ST with an explicit `iec2c`/`plc` binary and optional isolated telemetry.
// @sace-calls telemetry_sink
pub fn validate_st_with_tool(
    st_code: &str, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    validate_st_maybe_run(st_code, None, kind, bin, timeout, tag, telemetry_sink(telemetry))
}

/// Validate emitted IEC 61131-3 ST and compile+execute its `iec2c` C output against `expected`.
// @sace-calls telemetry_sink
pub fn validate_and_run_st_with_tool(
    st_code: &str, expected: i64, kind: StToolKind, bin: &Path, timeout: Duration, tag: &str, telemetry: Option<&Telemetry>,
) -> Result<(), (String, String)> {
    validate_st_maybe_run(st_code, Some(expected), kind, bin, timeout, tag, telemetry_sink(telemetry))
}

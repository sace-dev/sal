#![allow(dead_code)]
//! Shared test utilities for `sal-stdlib-ffi` integration tests: real `sal-native` runtime
//! linking, RAII temp directories, SAL string/bytes handles, FFI out-param wrappers, hex
//! decoding, and `sal` CLI execution with `--stdlib`.

use sal_stdlib_ffi::handles::ERR_OK;
use sal_stdlib_ffi::rt_bridge::{make_sal_bytes, make_sal_secret_bytes, make_sal_str};
use std::fs;
use std::io::Write;
use std::ops::Deref;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

/// Force the linker to retain `sal-native`'s `#[unsafe(no_mangle)] sal_rt_*` runtime symbols.
pub fn link_runtime() {
    let syms = sal_native::runtime::runtime_symbols();
    assert!(!syms.is_empty());
}

/// A fresh temporary directory removed automatically on drop.
pub struct TempDir(pub PathBuf);

impl TempDir {
    /// Creates an empty temporary directory tagged with `tag`.
    pub fn new(tag: &str) -> Self {
        let n = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!("sal_ffi_{tag}_{}_{n}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }

    /// Writes `app.sal` inside a fresh temporary directory and returns `(dir, file_path)`.
    pub fn with_app(tag: &str, src: &str) -> (Self, PathBuf) {
        let dir = Self::new(tag);
        let file = dir.0.join("app.sal");
        fs::write(&file, src).expect("write app.sal");
        (dir, file)
    }
}

impl Deref for TempDir {
    type Target = Path;

    fn deref(&self) -> &Path {
        &self.0
    }
}

impl AsRef<Path> for TempDir {
    fn as_ref(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

// @sace-calls link_runtime
/// A fresh SAL runtime `String` handle holding `text` (links `sal-native`).
pub fn sal_str(text: &str) -> i64 {
    link_runtime();
    make_sal_str(text).expect("runtime string")
}

/// A fresh SAL runtime `Bytes` handle holding `data`.
pub fn sal_bytes(data: &[u8]) -> i64 {
    make_sal_bytes(data).expect("runtime bytes")
}

/// A fresh SAL runtime `Secret<Bytes>` handle holding `data`.
pub fn sal_secret(data: &[u8]) -> i64 {
    make_sal_secret_bytes(data).expect("runtime secret bytes")
}

/// Runs an FFI call with an out-param: `(status, value)`.
pub fn call_out(f: impl FnOnce(Option<&mut i64>) -> i32) -> (i32, i64) {
    let mut out = 0;
    let status = f(Some(&mut out));
    (status, out)
}

// @sace-calls call_out
/// Runs an FFI call with an out-param: `Ok(value)` on `ERR_OK`, else `Err(status)`.
pub fn call_ok(f: impl FnOnce(Option<&mut i64>) -> i32) -> Result<i64, i32> {
    let (status, out) = call_out(f);
    if status == ERR_OK { Ok(out) } else { Err(status) }
}

/// Decodes a hex string (ignoring ASCII whitespace) into bytes.
pub fn hex_decode(text: &str) -> Vec<u8> {
    let clean: String = text.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    assert_eq!(clean.len() % 2, 0, "hex length must be even");
    (0..clean.len()).step_by(2).map(|i| u8::from_str_radix(&clean[i..i + 2], 16).expect("hex")).collect()
}

/// The repository's `stdlib/` root directory.
pub fn stdlib_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib")
}

// @sace-calls stdlib_root
/// Runs `sal` with `--stdlib=<repo>/stdlib` and optional piped `stdin`; returns `(Output, stdout+stderr)`.
pub fn run_sal(bin: &Path, args: &[&str], stdin: Option<&[u8]>) -> (Output, String) {
    let flag = format!("--stdlib={}", stdlib_root().display());
    let mut cmd = Command::new(bin);
    cmd.args(args).arg(&flag).stdout(Stdio::piped()).stderr(Stdio::piped());
    if stdin.is_some() {
        cmd.stdin(Stdio::piped());
    }
    let mut child = cmd.spawn().expect("spawn sal");
    if let Some(bytes) = stdin
        && let Some(mut pipe) = child.stdin.take()
    {
        pipe.write_all(bytes).expect("write stdin");
    }
    let out = child.wait_with_output().expect("wait for sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

// @sace-calls with_app
// @sace-calls run_sal
/// Locates the workspace `sal` binary (`$SAL_BIN`, else `<exe>/../sal`). When `probe` is
/// `Some((fn_name, src))`, verifies the binary registers the needed JIT exports (skipping stale
/// binaries in shared target dirs unless `$SAL_BIN` is set).
pub fn sal_bin(label: &str, probe: Option<(&str, &str)>) -> Option<PathBuf> {
    if let Some(bin) = std::env::var_os("SAL_BIN").map(PathBuf::from).filter(|p| p.is_file()) {
        return Some(bin);
    }
    let bin = std::env::current_exe().ok()?.parent()?.parent()?.join("sal");
    if !bin.is_file() {
        eprintln!("{label}: no `sal` binary at {} (run `cargo build -p sal-cli` first); skipping", bin.display());
        return None;
    }
    if let Some((fn_name, src)) = probe {
        let (_dir, app) = TempDir::with_app("probe", src);
        let (_, text) = run_sal(&bin, &["run", &app.to_string_lossy(), fn_name], None);
        if text.contains("not registered in JIT runtime") {
            eprintln!("{label}: {} predates required exports (set SAL_BIN or rebuild sal-cli); skipping", bin.display());
            return None;
        }
    }
    Some(bin)
}

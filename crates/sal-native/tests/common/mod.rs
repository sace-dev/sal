#![allow(dead_code)]

pub mod fixtures;
pub mod native;
pub mod range_cases;
pub mod wasm_parity;

use sal_native::aot::{link_c_harness, link_c_harness_with_libs};
use sal_native::runtime::reset_runtime_state;
use sal_native::compile_module_object;
use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard, PoisonError};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);
static RT_LOCK: Mutex<()> = Mutex::new(());

pub fn lock_and_reset() -> MutexGuard<'static, ()> {
    let guard = RT_LOCK.lock().unwrap_or_else(PoisonError::into_inner);
    reset_runtime_state();
    guard
}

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

pub fn node_available() -> bool {
    Command::new("node")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

pub fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

pub fn run_node_stdin(js: &str, stdin_payload: &str, label: &str) -> String {
    let mut child = Command::new("node")
        .args(["-e", js])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|e| panic!("spawn node for {label}: {e}"));
    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(stdin_payload.as_bytes())
            .unwrap_or_else(|e| panic!("write node stdin for {label}: {e}"));
    }
    let out = child
        .wait_with_output()
        .unwrap_or_else(|e| panic!("wait node for {label}: {e}"));
    assert!(
        out.status.success(),
        "{label} failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

pub fn run_node_wasm(bytes: &[u8], script_body: &str) {
    let hex = encode_hex(bytes);
    let js = format!(
        "const fs = require('fs');\n\
         const bytes = Uint8Array.from(Buffer.from(fs.readFileSync(0, 'utf8').trim(), 'hex'));\n\
         function mustTrap(label, fn) {{\n\
           let trapped = false;\n\
           try {{ fn(); }} catch (err) {{ trapped = err instanceof WebAssembly.RuntimeError; }}\n\
           if (!trapped) throw new Error('expected WASM trap for ' + label);\n\
         }}\n\
         WebAssembly.instantiate(bytes, {{}}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           {script_body}\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let _ = run_node_stdin(&js, &hex, "node WASM check");
}

pub fn run_node_wasm_with_loader(
    wasm_bytes: &[u8],
    js_loader: &str,
    raw_exports: bool,
    script_body: &str,
) {
    let hex = encode_hex(wasm_bytes);
    let loader_hex = encode_hex(js_loader.as_bytes());
    let raw_init = if raw_exports {
        "const { instance } = await WebAssembly.instantiate(bytes, {});\n\
         const e = instance.exports;\n"
    } else {
        ""
    };
    let js = format!(
        "const fs = require('fs');\n\
         const [hex, loaderHex] = fs.readFileSync(0, 'utf8').split('\\n');\n\
         const bytes = Uint8Array.from(Buffer.from(hex.trim(), 'hex'));\n\
         const loaderSrc = Buffer.from(loaderHex.trim(), 'hex').toString('utf8');\n\
         const url = 'data:text/javascript;base64,' + Buffer.from(loaderSrc, 'utf8').toString('base64');\n\
         function mustTrap(label, fn) {{\n\
           let trapped = false;\n\
           try {{ fn(); }} catch (err) {{ trapped = err instanceof WebAssembly.RuntimeError; }}\n\
           if (!trapped) throw new Error('expected WASM trap for ' + label);\n\
         }}\n\
         (async () => {{\n\
           {raw_init}\
           const mod = await import(url);\n\
           const loaded = await mod.instantiateSal(bytes);\n\
           {script_body}\n\
         }})().catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let _ = run_node_stdin(
        &js,
        &format!("{hex}\n{loader_hex}\n"),
        "node WASM loader check",
    );
}

pub fn parse_wasm_sections(bytes: &[u8]) -> Vec<(u8, usize)> {
    assert!(bytes.len() >= 8, "WASM binary shorter than 8-byte header");
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0", "invalid WASM 1.0 header");
    let mut pos = 8;
    let mut sections = Vec::new();
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let (mut len, mut shift) = (0usize, 0u32);
        loop {
            let b = bytes[pos];
            pos += 1;
            len |= usize::from(b & 0x7F) << shift;
            if b & 0x80 == 0 {
                break;
            }
            shift += 7;
        }
        assert!(pos + len <= bytes.len(), "section {id} truncated");
        sections.push((id, len));
        pos += len;
    }
    assert_eq!(pos, bytes.len());
    sections
}

pub fn compile_and_link_aot(
    module: &Module,
    c_main: &str,
    label: &str,
    shared_rt: Option<(&Path, &[String])>,
) -> (TempDir, PathBuf) {
    let artifact = compile_module_object(module)
        .unwrap_or_else(|e| panic!("AOT compile failed ({label}): {e}"));
    let dir = TempDir::new(label);
    let obj_path = dir.path().join("mod.o");
    let exe_path = dir.path().join("runner");
    fs::write(&obj_path, &artifact.object_bytes).expect("write .o");
    match shared_rt {
        Some((rt_lib, flags)) => {
            link_c_harness_with_libs(&obj_path, &[rt_lib], flags, c_main, &exe_path)
                .unwrap_or_else(|e| panic!("link_c_harness_with_libs failed ({label}): {e}"));
        }
        None => {
            link_c_harness(&obj_path, c_main, &exe_path)
                .unwrap_or_else(|e| panic!("link_c_harness failed ({label}): {e}"));
        }
    }
    (dir, exe_path)
}

pub fn run_aot_case(exe: &Path, arg: &str) -> Output {
    Command::new(exe)
        .arg(arg)
        .output()
        .expect("execute AOT binary")
}

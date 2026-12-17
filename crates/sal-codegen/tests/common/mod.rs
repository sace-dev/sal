#![allow(dead_code)]

use sal_codegen::aot::{link_c_harness, link_c_harness_with_libs};
use sal_codegen::runtime::reset_runtime_state;
use sal_codegen::{EmitError, EmitTarget, compile_module_object, emit_module};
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

// @sace-calls build_hosted_prog
// @sace-calls find_host_tool
// @sace-calls node_available
/// Emits `module` for a hosted target (C11, Rust, Swift, JS, or Kotlin), compiles it with the
/// host toolchain, and runs `func(k)` for every `k` (`None` per case = trap; `None` overall
/// when the host toolchain is unavailable or target is device-only).
pub fn run_hosted_emitted(
    target: EmitTarget,
    module: &Module,
    func: &str,
    i32_arg: bool,
    label: &str,
    ks: &[i64],
) -> Option<Vec<Option<String>>> {
    let code = emit_module(module, target).unwrap_or_else(|e| panic!("emit {target:?}: {e}"));
    let dir = TempDir::new(&format!("{label}_{target:?}"));
    let one = |mut cmd: Command| {
        let out = cmd.output().unwrap_or_else(|e| panic!("run {target:?}: {e}"));
        out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
    };
    let native = |bin: PathBuf| -> Vec<Option<String>> {
        ks.iter().map(|k| {
            let mut c = Command::new(&bin);
            c.arg(k.to_string());
            one(c)
        }).collect()
    };
    Some(match target {
        EmitTarget::C => {
            let ty = if i32_arg { "int32_t" } else { "int64_t" };
            let main = format!("#include <stdio.h>\n#include <stdlib.h>\nint main(int argc, char **argv) {{\n  if (argc < 2) return 2;\n  printf(\"%lld\\n\", (long long){func}(({ty})atoll(argv[1])));\n  return 0;\n}}\n");
            native(build_hosted_prog(dir.path(), "prog.c", &format!("{code}\n{main}"), "cc", &["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]))
        }
        EmitTarget::Rust => {
            let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
            let ty = if i32_arg { "i32" } else { "i64" };
            let main = format!("fn main() {{\n    let k: {ty} = std::env::args().nth(1).and_then(|a| a.parse().ok()).unwrap_or(0);\n    println!(\"{{}}\", {func}(k));\n}}\n");
            native(build_hosted_prog(dir.path(), "prog.rs", &format!("{code}\n{main}"), &rustc, &["-O", "-D", "warnings"]))
        }
        EmitTarget::Swift => {
            let swiftc = find_host_tool("swiftc")?;
            let ty = if i32_arg { "Int32" } else { "Int64" };
            let main = format!("print({func}({ty}(CommandLine.arguments[1]) ?? 0))\n");
            native(build_hosted_prog(dir.path(), "main.swift", &format!("{code}\n{main}"), &swiftc.to_string_lossy(), &["-Onone"]))
        }
        EmitTarget::Js => {
            if !node_available() {
                return None;
            }
            fs::write(dir.path().join("mod.mjs"), code).unwrap_or_else(|e| panic!("write JS: {e}"));
            let driver = format!("import {{ {func} }} from './mod.mjs';\nconsole.log(String({func}(BigInt(process.argv[2]))));\n");
            fs::write(dir.path().join("run.mjs"), driver).unwrap_or_else(|e| panic!("write JS driver: {e}"));
            ks.iter().map(|k| {
                let mut c = Command::new("node");
                c.arg(dir.path().join("run.mjs")).arg(k.to_string());
                one(c)
            }).collect()
        }
        EmitTarget::Kotlin => {
            let kotlinc = find_host_tool("kotlinc")?;
            let suffix = if i32_arg { "" } else { "L" };
            let mut main = String::from("fun main() {\n");
            for k in ks {
                let _ = writeln!(main, "    println(try {{ {func}({k}{suffix}).toString() }} catch (e: Throwable) {{ \"TRAP\" }})");
            }
            fs::write(dir.path().join("Prog.kt"), code).unwrap_or_else(|e| panic!("write Kotlin: {e}"));
            fs::write(dir.path().join("Main.kt"), main + "}\n").unwrap_or_else(|e| panic!("write Kotlin main: {e}"));
            let jar = dir.path().join(format!("{label}.jar"));
            let mut kc = Command::new(&kotlinc);
            kc.arg(dir.path().join("Prog.kt")).arg(dir.path().join("Main.kt")).args(["-include-runtime", "-nowarn", "-d"]).arg(&jar);
            assert!(one(kc).is_some(), "kotlinc failed");
            let mut java = Command::new("java");
            java.arg("-jar").arg(&jar);
            one(java).unwrap_or_default().lines().map(|l| (l != "TRAP").then(|| l.to_string())).collect()
        }
        EmitTarget::Wgsl | EmitTarget::St | EmitTarget::Quint => return None,
    })
}

/// Writes `source` to `dir/file` and compiles it with `compiler args.. file -o prog`.
pub fn build_hosted_prog(dir: &Path, file: &str, source: &str, compiler: &str, args: &[&str]) -> PathBuf {
    let (src, bin) = (dir.join(file), dir.join("prog"));
    fs::write(&src, source).unwrap_or_else(|e| panic!("write {file}: {e}"));
    let out = Command::new(compiler).args(args).arg(&src).arg("-o").arg(&bin).output().unwrap_or_else(|e| panic!("spawn {compiler}: {e}"));
    assert!(out.status.success(), "{compiler} failed:\n{}\n{source}", String::from_utf8_lossy(&out.stderr));
    bin
}

/// Locates an optional host compiler (e.g., `swiftc`, `kotlinc`) on `PATH` or `~/.local/bin`.
pub fn find_host_tool(name: &str) -> Option<PathBuf> {
    let home = std::env::var("HOME").unwrap_or_default();
    [PathBuf::from(name), PathBuf::from(format!("{home}/.local/bin/{name}"))]
        .into_iter()
        .find(|c| ["--version", "-version"].iter().any(|p| Command::new(c).arg(p).output().is_ok_and(|o| o.status.success())))
}

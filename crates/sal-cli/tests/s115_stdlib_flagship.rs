//! SAL 1.1.5 Wave 4A: the Stdlib v1 flagship gate, all 15 `stdlib::*` namespaces as one system.
//!
//! * `burnin/stdlib_sal.sh` (`sal check` + `sal test` over the whole `stdlib/` tree) passes with
//!   this build's `sal`, and every stored `.sal` file is in `sal fmt` canonical form.
//! * One flagship program (`s115_stdlib_flagship/program_*.rs`) uses every namespace together:
//!   bytes, utf8, encoding, hash, text, json, time, log, os, fs, ipc, proc, crypto (+ `compat`),
//!   sqlite and http (a loopback `PostQuantumStrict` TLS 1.3 exchange on `X25519MLKEM768`). It
//!   passes under the Cranelift JIT (`sal test --stdlib`) and as a standalone LLVM `-O3`
//!   executable: `sal build --release` object + a C `main` linked with `libsal_stdlib_ffi.a` and
//!   `libsal_rt.a` (`-lpthread -ldl -lm`).
//! * `sal-stdlib-ffi` depends on neither AWS-LC nor OpenSSL, and its JIT symbol table is unique
//!   and covers every hosted subsystem.
//! * Matching a call result `Result<record with a Secret<Bytes> field, _>` (`sigKeygen`) builds
//!   natively and leaks nothing (fixed here: `verify_mir_native` rejected the release pass's
//!   `$rb` bindings, and the scrubbed scrutinee's secret buffer was never released).

use std::collections::BTreeSet;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

#[path = "s115_stdlib_flagship/program_core.rs"]
mod program_core;

#[path = "s115_stdlib_flagship/program_net.rs"]
mod program_net;

/// The 15 stdlib namespaces, one directory each under `stdlib/`.
const NAMESPACES: [&str; 15] =
    ["bytes", "crypto", "encoding", "fs", "hash", "http", "ipc", "json", "log", "os", "proc", "sqlite", "text", "time", "utf8"];

/// The C `main` of the standalone flagship binary.
const HARNESS_C: &str = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t flagshipMain(void);\nint main(void) {\n  int64_t r = flagshipMain();\n  printf(\"flagshipMain() = %lld\\n\", (long long)r);\n  return r == 42 ? 0 : 1;\n}\n";

fn workspace_root() -> PathBuf {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..").join("..");
    fs::canonicalize(&root).unwrap_or(root)
}

fn sal_bin() -> PathBuf {
    PathBuf::from(env!("CARGO_BIN_EXE_sal"))
}

/// `(cargo target dir, profile dir)` of the `sal` binary under test.
fn target_dirs() -> (PathBuf, PathBuf) {
    let profile = sal_bin().parent().expect("sal has a parent dir").to_path_buf();
    let target = profile.parent().expect("profile dir has a parent").to_path_buf();
    (target, profile)
}

fn run(cmd: &mut Command) -> (Output, String) {
    let out = cmd.output().expect("spawn command");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

/// Runs this build's `sal` in `cwd` (no `$SAL_STDLIB_DIR`; `CARGO_TARGET_DIR` names the target
/// dir that built it, so `sal build` finds the `sal-native` rlib for `libsal_rt.a`).
fn sal(args: &[&str], cwd: &Path) -> (Output, String) {
    let (target, _) = target_dirs();
    run(Command::new(sal_bin()).args(args).current_dir(cwd).env_remove("SAL_STDLIB_DIR").env("CARGO_TARGET_DIR", target))
}

/// Every `.sal` file under `dir`, sorted (symbolic links are skipped, like `--stdlib`).
fn sal_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir).expect("read stdlib dir").map(|e| e.expect("dir entry").path()).collect();
    entries.sort();
    for path in entries {
        let meta = fs::symlink_metadata(&path).expect("stat stdlib entry");
        if meta.is_dir() {
            sal_files(&path, out);
        } else if meta.is_file() && path.extension().is_some_and(|e| e == "sal") {
            out.push(path);
        }
    }
}

/// The flagship program: every `PART_*` chunk in order.
fn flagship_source() -> String {
    [
        program_core::PART_0,
        program_core::PART_1,
        program_core::PART_2,
        program_net::PART_3,
        program_net::PART_4,
        program_net::PART_5,
        program_net::PART_6,
    ]
    .concat()
}

/// `cargo build -p sal-stdlib-ffi` in the profile and target dir of the `sal` under test, so
/// `libsal_stdlib_ffi.a` is uplifted next to it; returns the archive path.
fn stdlib_ffi_archive() -> PathBuf {
    let (target, profile) = target_dirs();
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut cmd = Command::new(cargo);
    cmd.args(["build", "-q", "-p", "sal-stdlib-ffi"]).current_dir(workspace_root()).env("CARGO_TARGET_DIR", &target);
    if profile.file_name().is_some_and(|p| p == "release") {
        cmd.arg("--release");
    }
    let (out, text) = run(&mut cmd);
    assert!(out.status.success(), "cargo build -p sal-stdlib-ffi:\n{text}");
    let archive = profile.join("libsal_stdlib_ffi.a");
    assert!(archive.is_file(), "no {} after cargo build", archive.display());
    archive
}

#[test]
fn stdlib_sal_script_passes_entire_stdlib() {
    let root = workspace_root();
    let stdlib = root.join("stdlib");
    for ns in NAMESPACES {
        let mut files = Vec::new();
        sal_files(&stdlib.join(ns), &mut files);
        let header = format!("namespace stdlib.{ns}");
        assert!(!files.is_empty(), "stdlib/{ns} has no .sal files");
        for file in &files {
            let text = fs::read_to_string(file).expect("read stdlib file");
            assert!(text.starts_with(&header), "{} must declare `{header}`", file.display());
        }
    }
    let script = root.join("burnin").join("stdlib_sal.sh");
    let (out, text) = run(Command::new("bash").arg(&script).current_dir(&root).env("SAL_BIN", sal_bin()).env_remove("SAL_STDLIB_DIR"));
    assert!(out.status.success(), "burnin/stdlib_sal.sh failed:\n{text}");
    assert!(text.contains("OK `--stdlib`") && text.contains("stdlib_sal: OK"), "{text}");
    assert!(text.contains(" passed, 0 failed"), "every stdlib test passes:\n{text}");
    let mut files = Vec::new();
    sal_files(&stdlib, &mut files);
    let mut args = vec!["fmt".to_string(), "--check".to_string()];
    args.extend(files.iter().map(|f| f.display().to_string()));
    let refs: Vec<&str> = args.iter().map(String::as_str).collect();
    let (out, text) = sal(&refs, &root);
    assert!(out.status.success(), "`sal fmt --check` over {} stdlib files:\n{text}", files.len());
    eprintln!("flagship: stdlib_sal.sh + fmt --check OK over {} .sal files in {} namespaces", files.len(), NAMESPACES.len());
}

#[test]
fn flagship_app_runs_in_jit_and_as_standalone_llvm_o3_binary() {
    let dir = common::TempDir::new("app");
    let src = flagship_source();
    for ns in NAMESPACES {
        assert!(src.contains(&format!("stdlib::{ns}::")), "the flagship must use stdlib::{ns}");
    }
    assert!(src.contains("stdlib::crypto::compat::sha256"), "the flagship must use stdlib::crypto::compat");
    fs::write(dir.0.join("flagship.sal"), &src).expect("write flagship.sal");
    let flag = format!("--stdlib={}", workspace_root().join("stdlib").display());

    let (out, text) = sal(&["test", &flag, "--filter", "flagship app", "flagship.sal"], &dir.0);
    assert!(out.status.success() && text.contains("1 passed, 0 failed"), "Cranelift JIT flagship:\n{text}");

    fs::copy(stdlib_ffi_archive(), dir.0.join("libsal_stdlib_ffi.a")).expect("stage libsal_stdlib_ffi.a");
    let build = ["build", "--release", &flag, "--entry", "flagshipMain", "flagship.sal", "-o", "flagship.o"];
    let (out, text) = sal(&build, &dir.0);
    assert!(out.status.success(), "LLVM -O3 flagship object:\n{text}");
    assert!(text.contains("stdlib FFI archive:"), "sal build stages the stdlib archive:\n{text}");
    assert!(dir.0.join("libsal_rt.a").is_file(), "sal build stages libsal_rt.a:\n{text}");

    fs::write(dir.0.join("flagship_main.c"), HARNESS_C).expect("write C harness");
    let link = ["flagship_main.c", "flagship.o", "libsal_stdlib_ffi.a", "libsal_rt.a", "-lpthread", "-ldl", "-lm", "-o", "flagship"];
    let (out, text) = run(Command::new("cc").args(link).current_dir(&dir.0));
    assert!(out.status.success(), "cc flagship.o libsal_stdlib_ffi.a libsal_rt.a:\n{text}");

    let exe = dir.0.join("flagship");
    let (out, text) = run(Command::new(&exe).current_dir(&dir.0));
    assert!(out.status.success() && text.contains("flagshipMain() = 42"), "standalone flagship: {:?}\n{text}", out.status);
    let size = fs::metadata(&exe).map_or(0, |m| m.len());
    eprintln!("flagship: JIT PASS; standalone LLVM -O3 binary {size} bytes returned 42");
}

/// `match` on a call result `Result<record with a Secret<Bytes> field, _>` (the shape of
/// `sigKeygen` / `kemKeygen`): `leakProbe` returns `1000 * leaked allocations + 42`.
const SECRET_RESULT_SAL: &str = r"extern function sal_rt_live_allocations() returns Int effects [ffi]

record KP
  pk: Bytes
  sk: Secret<Bytes>
end

function mk() returns Result<KP, Int> effects [alloc]
do
  let mut a = bytesNew()
  bytesPush(a, 1)
  let mut b = bytesNew()
  bytesPush(b, 2)
  let k = KP(pk: a, sk: secret(b))
  return Ok(k)
end

function useKey(k: Secret<Bytes>) returns Int effects none
do
  return 1
end

function inner() returns Int effects [alloc]
do
  match mk()
    case Ok(kp)
      return useKey(kp.sk) + 41
    case Err(_)
      return 0
  end
end

function leakProbe() returns Int effects [alloc, ffi]
do
  let before = sal_rt_live_allocations()
  let r = inner()
  let r2 = inner()
  return (sal_rt_live_allocations() - before) * 1000 + r
end
";

/// The C `main` that prints `leakProbe()`.
const LEAK_HARNESS_C: &str = "#include <stdint.h>\n#include <stdio.h>\nextern int64_t leakProbe(void);\nint main(void) {\n  printf(\"leakProbe() = %lld\\n\", (long long)leakProbe());\n  return 0;\n}\n";

/// W4A fix: such a `match` used to fail `verify_mir_native` on every native backend (`$rb`
/// release bindings "not dropped (scrubbed)"), and the scrub `Drop` of the scrutinee zeroed the
/// secret handle before its release, leaking the buffer. Both JIT and LLVM -O3 now leak nothing.
#[test]
fn secret_record_results_release_without_leaks() {
    let dir = common::TempDir::new("leak");
    fs::write(dir.0.join("leak.sal"), SECRET_RESULT_SAL).expect("write leak.sal");
    let (out, text) = sal(&["run", "leak.sal", "leakProbe"], &dir.0);
    assert!(out.status.success() && text.contains("leakProbe([]) = 42"), "JIT:\n{text}");
    let (out, text) = sal(&["build", "--release", "--entry", "leakProbe", "leak.sal", "-o", "leak.o"], &dir.0);
    assert!(out.status.success(), "LLVM -O3:\n{text}");
    fs::write(dir.0.join("leak_main.c"), LEAK_HARNESS_C).expect("write C harness");
    let link = ["leak_main.c", "leak.o", "libsal_rt.a", "-lpthread", "-ldl", "-lm", "-o", "leak"];
    let (out, text) = run(Command::new("cc").args(link).current_dir(&dir.0));
    assert!(out.status.success(), "cc:\n{text}");
    let (out, text) = run(&mut Command::new(dir.0.join("leak")));
    assert!(out.status.success() && text.contains("leakProbe() = 42"), "LLVM -O3 binary:\n{text}");
}

// @sace-calls stdlib_jit_symbols
// @sace-calls runtime_symbols
#[test]
fn zero_awslc_zero_openssl_in_stdlib_ffi() {
    let root = workspace_root();
    let manifest = fs::read_to_string(root.join("crates").join("sal-stdlib-ffi").join("Cargo.toml")).expect("read sal-stdlib-ffi manifest");
    let deps = manifest.split("[dependencies]").nth(1).and_then(|s| s.split("\n[").next()).expect("a [dependencies] table");
    let names: Vec<&str> = deps.lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).filter_map(|l| l.split('=').next()).map(str::trim).collect();
    assert!(names.contains(&"libcrux-ml-kem") && names.contains(&"rustls"), "{names:?}");
    for name in &names {
        let lower = name.to_ascii_lowercase();
        assert!(!["aws-lc", "aws_lc", "openssl", "boring"].iter().any(|b| lower.contains(b)) && lower != "ring", "banned crypto backend `{name}`");
    }
    let rustls = deps.lines().find(|l| l.trim_start().starts_with("rustls =")).expect("rustls dependency");
    assert!(rustls.contains("default-features = false"), "rustls defaults pull in aws-lc-rs: {rustls}");
    let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let tree_args = ["tree", "-p", "sal-stdlib-ffi", "-e", "normal,build", "--prefix", "none", "--offline"];
    let (out, tree) = run(Command::new(cargo).args(tree_args).current_dir(&root));
    assert!(out.status.success(), "cargo tree -p sal-stdlib-ffi:\n{tree}");
    let crates: BTreeSet<&str> = tree.lines().filter_map(|l| l.split_whitespace().next()).collect();
    assert!(crates.contains("libcrux-ml-dsa") && crates.contains("rusqlite"), "{crates:?}");
    for banned in ["aws-lc-rs", "aws-lc-sys", "aws-lc-fips-sys", "openssl", "openssl-sys", "boring-sys", "ring"] {
        assert!(!crates.contains(banned), "sal-stdlib-ffi resolves `{banned}` (transitively)");
    }

    // The exports call `sal_rt_*` (`rt_bridge`): keep the `sal-native` runtime linked in.
    assert!(!sal_codegen::runtime::runtime_symbols().is_empty());
    let symbols = sal_stdlib_ffi::stdlib_jit_symbols();
    let unique: BTreeSet<&str> = symbols.iter().map(|(name, _)| *name).collect();
    assert_eq!(unique.len(), symbols.len(), "duplicate sal_std_* JIT symbols");
    assert!(symbols.iter().all(|(name, addr)| name.starts_with("sal_std_") && !addr.is_null()), "{symbols:?}");
    let mut counts = Vec::new();
    for sub in ["time", "log", "os", "fs", "ipc", "proc", "crypto", "crypto_compat", "http", "sqlite"] {
        let prefix = format!("sal_std_{sub}_");
        let n = unique.iter().filter(|name| name.starts_with(&prefix)).count();
        assert!(n > 0, "no sal_std_{sub}_* export in {unique:?}");
        counts.push(format!("{sub}={n}"));
    }
    eprintln!("flagship: {} unique sal_std_* JIT symbols ({})", unique.len(), counts.join(", "));
}

mod common;

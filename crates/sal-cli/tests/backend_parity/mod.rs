//! Shared cross-backend parity harness: one integer-ABI SAL module runs on the Cranelift JIT,
//! LLVM `-O3` and `-Oz` objects, the Cranelift AOT object, WebAssembly (node) and the Lean
//! extraction (`#eval`), and every backend must return the reference value of every case.
//! A missing clang skips the LLVM/AOT rows with a note; a missing node or Lean 4.36 fails closed
//! unless `SAL_ALLOW_MISSING_TOOLS` explicitly allows skipping it.

#![allow(dead_code)]

use sal_codegen::aot::link_c_harness;
use sal_codegen::emit::{LeanEmitOptions, emit_lean_from_module};
use sal_codegen::llvm::find_clang;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, compile_module_wasm};
use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::Command;

// Also loaded by the other shared test module (common or backend_parity) in one binary.
#[allow(clippy::duplicate_mod)]
#[path = "../../../sal-prove/tests/common/missing_tools.rs"]
mod missing_tools;

/// `(function, Int arguments, expected Int result)`.
pub type Case = (&'static str, Vec<i64>, i64);

/// The LLVM IR of the `-O3` and `-Oz` builds, for codegen assertions.
pub struct Report {
    pub ir_o3: String,
    pub ir_oz: String,
}

pub fn temp_dir(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_backend_parity_{label}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

pub fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    module
}

fn c_lit(v: i64) -> String {
    if v == i64::MIN { "INT64_MIN".to_string() } else { format!("{v}LL") }
}

/// A C `main` printing every case's result on its own line.
fn c_main(cases: &[Case]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (name, args, _) in cases {
        decls.insert(*name, if args.is_empty() { "void".to_string() } else { vec!["int64_t"; args.len()].join(", ") });
        let call: Vec<String> = args.iter().map(|a| c_lit(*a)).collect();
        let _ = writeln!(body, "  printf(\"%lld\\n\", (long long){name}({}));", call.join(", "));
    }
    let mut out = String::from("#include <stdint.h>\n#include <stdio.h>\n");
    for (name, params) in decls {
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(out, "int main(void) {{\n{body}  return 0;\n}}\n");
    out
}

/// Links `object` with the case harness, runs it and compares every printed line.
pub fn run_object(label: &str, dir: &Path, object: &[u8], cases: &[Case]) {
    let (obj, exe) = (dir.join(format!("{label}.o")), dir.join(label));
    std::fs::write(&obj, object).expect("write object");
    link_c_harness(&obj, &c_main(cases), &exe).unwrap_or_else(|e| panic!("{label}: link: {e}"));
    let out = Command::new(&exe).output().expect("run harness");
    assert!(out.status.success(), "{label}: harness failed: {}", String::from_utf8_lossy(&out.stderr));
    let text = String::from_utf8_lossy(&out.stdout);
    let got: Vec<&str> = text.lines().collect();
    assert_eq!(got.len(), cases.len(), "{label}: printed {text}");
    for ((name, args, want), line) in cases.iter().zip(got) {
        assert_eq!(line.trim(), want.to_string(), "{label}: {name}{args:?}");
    }
}

pub fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some()
        || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

pub fn lean_command() -> Command {
    if let Some(p) = std::env::var_os("SAL_LEAN") {
        return Command::new(p);
    }
    let home = std::env::var_os("HOME").unwrap_or_default();
    let mut cmd = Command::new(PathBuf::from(home).join(".elan/bin/lean"));
    cmd.arg("+leanprover/lean4:v4.36.0");
    cmd
}

/// `#eval`s every case on the Lean extraction of `module`.
pub fn run_lean(label: &str, dir: &Path, module: &Module, cases: &[Case]) {
    let opts = LeanEmitOptions { namespace: "Parity".into(), source: format!("{label}.sal"), allow_unproved: true, ..LeanEmitOptions::default() };
    let mut lean = emit_lean_from_module(module, None, &opts).unwrap_or_else(|e| panic!("{label}: emit lean: {e}")).source;
    lean.push_str("\ndef showR (x : Except SalRt.SalFault Int64) : String :=\n  match x with\n  | .ok v => s!\"ok {v.toInt}\"\n  | .error _ => \"fault\"\n\n");
    lean.push_str("def parityCases : List String := [\n");
    for (name, args, _) in cases {
        let call = std::iter::once(format!("Parity.{name}")).chain(args.iter().map(|a| format!("({a} : Int64)"))).collect::<Vec<_>>();
        let _ = writeln!(lean, "  showR ({}),", call.join(" "));
    }
    lean.push_str("]\n\n#eval parityCases.forM IO.println\n");
    let file = dir.join("Parity.lean");
    std::fs::write(&file, &lean).expect("write lean");
    let run = lean_command().arg(&file).output().expect("run lean");
    let stdout = String::from_utf8_lossy(&run.stdout);
    assert!(run.status.success(), "{label}: lean failed:\n{stdout}\n{}", String::from_utf8_lossy(&run.stderr));
    let got: Vec<&str> = stdout.lines().filter(|l| l.starts_with("ok ") || *l == "fault").collect();
    assert_eq!(got.len(), cases.len(), "{label}: lean printed:\n{stdout}");
    for ((name, args, want), line) in cases.iter().zip(got) {
        assert_eq!(line, format!("ok {want}"), "{label}: Lean {name}{args:?}");
    }
}

fn node_available() -> bool {
    Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// Whether the Lean 4.36 toolchain is available. A missing one fails closed (panics) unless
/// `SAL_ALLOW_MISSING_TOOLS` explicitly allows skipping `lean`, in which case `false`.
// @sace-calls lean_available
pub fn require_lean() -> bool {
    missing_tools::require_available("lean", "SAL_LEAN (or elan's ~/.elan/bin/lean)", lean_available())
}

/// Whether `node` runs, failing closed as [`require_lean`].
// @sace-calls node_available
pub fn require_node() -> bool {
    missing_tools::require_available("node", "PATH (`node` has no override variable)", node_available())
}

/// Whether Z3 is available (`$SAL_Z3`, else `z3` on `PATH`), failing closed as [`require_lean`].
pub fn require_z3() -> bool {
    let found = std::env::var_os("SAL_Z3").is_some() || Command::new("z3").arg("-version").output().is_ok_and(|o| o.status.success());
    missing_tools::require_available("z3", "SAL_Z3", found)
}

/// Runs every case on every available backend; returns the LLVM IR for codegen checks.
pub fn run_all_backends(label: &str, src: &str, cases: &[Case]) -> Report {
    run_backends(label, src, cases, true)
}

/// Runs every case on every available backend; returns the LLVM IR for codegen checks.
pub fn run_backends(label: &str, src: &str, cases: &[Case], include_lean: bool) -> Report {
    let module = checked(src);
    let dir = temp_dir(label);
    let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("{label}: JIT: {e}"));
    for (name, args, want) in cases {
        assert_eq!(jit.call_i64(name, args).unwrap_or_else(|e| panic!("{label}: JIT {name}: {e}")), *want, "{label}: JIT {name}{args:?}");
    }
    let mut report = Report { ir_o3: String::new(), ir_oz: String::new() };
    if find_clang().is_some() {
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
            run_object(&format!("llvm_{opt:?}"), &dir, &art.object_bytes, cases);
            if opt == LlvmOptLevel::O3 { report.ir_o3 = art.ir } else { report.ir_oz = art.ir }
        }
        let aot = compile_module_object(&module).unwrap_or_else(|e| panic!("{label}: AOT: {e}"));
        run_object("aot", &dir, &aot.object_bytes, cases);
    } else {
        eprintln!("{label}: skipping LLVM/AOT execution (no clang)");
    }
    if require_node() {
        let wasm = compile_module_wasm(&module).unwrap_or_else(|e| panic!("{label}: WASM: {e}"));
        for (name, args, want) in cases {
            let got = run_wasm_with_runtime(&wasm.bytes, name, args).unwrap_or_else(|e| panic!("{label}: WASM {name}{args:?}: {e}"));
            assert_eq!(got, *want, "{label}: WASM {name}{args:?}");
        }
    }
    if include_lean && require_lean() {
        run_lean(label, &dir, &module, cases);
    }
    let _ = std::fs::remove_dir_all(&dir);
    report
}

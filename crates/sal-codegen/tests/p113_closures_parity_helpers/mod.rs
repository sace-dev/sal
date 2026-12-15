//! Drivers for `p113_closures_parity`: the real-source front end (parse, pretty fixpoint, check,
//! monomorphization + verified `SAL-MIR`), the `sal-burnin` reference interpreter, Cranelift AOT,
//! LLVM (`-O3` / `-Oz`), WebAssembly under node, and the five hosted source emitters.
//!
//! Every runner returns one `Option<String>` per input `k`: the printed result, or `None` for a
//! trap. Missing host toolchains are reported on stderr and yield `None` overall (skip).

use super::common::{TempDir, compile_and_link_aot, node_available, run_aot_case, run_hosted_emitted, run_node_wasm};
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, eval_checked_module_with_args};
use sal_codegen::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_codegen::llvm::find_clang;
use sal_codegen::mir::{lower_module_to_mir, verify_mir};
use sal_codegen::{EmitTarget, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_wasm, monomorphize_module};
use sal_core::ast::Module;
use sal_core::{check_module, parse_module, pretty_print_module};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

/// Integer width of the entry function's single parameter and result.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Width {
    I32,
    I64,
}

impl Width {
    fn c(self) -> &'static str {
        match self {
            Self::I32 => "int32_t",
            Self::I64 => "int64_t",
        }
    }
}

/// Expected `(k, result)` rows; `None` means every backend must trap.
pub type Expected = [(i64, Option<i64>)];

/// Parses and checks real SAL source, panicking with every checker diagnostic.
pub fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:#?}\n{src}", e.diagnostics);
    }
    module
}

/// Parses and checks real SAL source, requires a pretty-printer fixpoint that reparses, then
/// runs monomorphization plus `lower_module_to_mir` and `verify_mir`.
pub fn front_end(src: &str) -> Module {
    let module = checked(src);
    let printed = pretty_print_module(&module);
    let reparsed = parse_module(&printed).unwrap_or_else(|e| panic!("pretty output does not reparse: {e}\n{printed}"));
    assert_eq!(pretty_print_module(&reparsed), printed, "pretty-printer is not a fixpoint");
    monomorphize_module(&module).unwrap_or_else(|e| panic!("monomorphize_module: {e}"));
    let mir = lower_module_to_mir(&module, None).unwrap_or_else(|e| panic!("lower_module_to_mir: {e}"));
    verify_mir(&mir).unwrap_or_else(|e| panic!("verify_mir: {e}"));
    module
}

/// The pretty-printed form of `src` still checks, so printing preserved its meaning.
pub fn assert_printed_checks(src: &str) {
    let _ = checked(&pretty_print_module(&checked(src)));
}

/// `func(k)` in the `sal-burnin` reference interpreter (which faults past 64 nested calls), on a
/// 256 MiB stack: in debug builds its recursion overflows the 2 MiB test-thread stack first.
pub fn interpret(module: &Module, func: &str, width: Width, ks: &[i64]) -> Vec<Option<String>> {
    let eval = |k: i64| {
        let arg = match width {
            Width::I32 => EvalValue::Int32(i32::try_from(k).unwrap_or_else(|_| panic!("k={k} is not Int32"))),
            Width::I64 => EvalValue::Int(k),
        };
        match eval_checked_module_with_args(module, func, &[arg], 10_000_000).unwrap_or_else(|e| panic!("interpreter: {e}")) {
            EvalOutcome::Value(EvalValue::Int32(v)) => Some(v.to_string()),
            EvalOutcome::Value(EvalValue::Int(v)) => Some(v.to_string()),
            EvalOutcome::Value(other) => panic!("interpreter {func}({k}) returned {other:?}"),
            EvalOutcome::Fault(fault) => {
                eprintln!("interpreter {func}({k}) faulted: {fault:?}");
                None
            }
        }
    };
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new().stack_size(256 << 20).spawn_scoped(scope, || ks.iter().map(|&k| eval(k)).collect());
        worker.unwrap_or_else(|e| panic!("spawn interpreter thread: {e}")).join().unwrap_or_else(|e| std::panic::resume_unwind(e))
    })
}

/// Asserts `got` (one entry per row of `want`) prints exactly the expected results.
pub fn assert_rows(label: &str, got: &[Option<String>], want: &Expected) {
    assert_eq!(got.len(), want.len(), "{label} printed {got:?}");
    for (&(k, expected), got) in want.iter().zip(got) {
        assert_eq!(got.as_deref(), expected.map(|v| v.to_string()).as_deref(), "{label}: k={k}");
    }
}

/// A C `main` calling `func(argv[1])`; with `live`, it also prints the live heap allocations.
pub fn c_main(func: &str, width: Width, live: bool) -> String {
    let ty = width.c();
    let mut c = String::from("#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n");
    let _ = writeln!(c, "static void on_trap(int sig) {{ _Exit(100 + sig); }}\nextern {ty} {func}({ty});");
    if live {
        c.push_str("extern int64_t sal_rt_live_allocations(void);\n");
    }
    c.push_str("int main(int argc, char **argv) {\n  signal(SIGILL, on_trap); signal(SIGTRAP, on_trap); signal(SIGFPE, on_trap);\n");
    c.push_str("  signal(SIGSEGV, on_trap); signal(SIGABRT, on_trap);\n  if (argc < 2) return 2;\n");
    let _ = writeln!(c, "  long long r = (long long){func}(({ty})atoll(argv[1]));");
    if live {
        c.push_str("  printf(\"%lld %lld\\n\", r, (long long)sal_rt_live_allocations());\n  return 0;\n}\n");
    } else {
        c.push_str("  printf(\"%lld\\n\", r);\n  return 0;\n}\n");
    }
    c
}

fn run_exe(exe: &Path, ks: &[i64]) -> Vec<Option<String>> {
    ks.iter()
        .map(|k| {
            let out = run_aot_case(exe, &k.to_string());
            out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_string())
        })
        .collect()
}

/// Cranelift AOT object linked with `c_main` and the static SAL runtime.
pub fn aot(module: &Module, func: &str, width: Width, ks: &[i64], live: bool) -> Vec<Option<String>> {
    let rt = TempDir::new("p113_rt");
    let archive = rt.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).unwrap_or_else(|e| panic!("runtime staticlib: {e}"));
    let (_dir, exe) = compile_and_link_aot(module, &c_main(func, width, live), "p113_aot", Some((&archive, &flags)));
    run_exe(&exe, ks)
}

/// LLVM `-O3` and `-Oz` objects linked with `c_main` and the static SAL runtime (`None`
/// without `clang`).
pub fn llvm(module: &Module, func: &str, width: Width, ks: &[i64], live: bool) -> Option<Vec<(LlvmOptLevel, Vec<Option<String>>)>> {
    if find_clang().is_none() {
        eprintln!("SKIP p113 LLVM `{func}`: no clang found");
        return None;
    }
    let dir = TempDir::new("p113_llvm");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).unwrap_or_else(|e| panic!("runtime staticlib: {e}"));
    let runs = [LlvmOptLevel::O3, LlvmOptLevel::Oz].map(|opt| {
        let art = compile_module_llvm_object(module, &LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() }).unwrap_or_else(|e| panic!("LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).unwrap_or_else(|e| panic!("write LLVM object: {e}"));
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, &c_main(func, width, live), &exe)
            .unwrap_or_else(|e| panic!("link LLVM {opt:?}: {e}\n{}", art.ir));
        (opt, run_exe(&exe, ks))
    });
    Some(runs.to_vec())
}

/// WebAssembly binary under node: `Int32` crosses as a JS number, `Int` as a `BigInt`.
pub fn wasm(module: &Module, func: &str, width: Width, want: &Expected) {
    let artifact = compile_module_wasm(module).unwrap_or_else(|e| panic!("WASM compile: {e}"));
    if !node_available() {
        eprintln!("SKIP p113 WASM `{func}`: node not found");
        return;
    }
    let suffix = if width == Width::I64 { "n" } else { "" };
    let mut script = String::new();
    for &(k, expected) in want {
        let call = format!("e.{func}({k}{suffix})");
        let _ = match expected {
            Some(v) => writeln!(script, "if ({call} !== {v}{suffix}) throw new Error('{func}({k}) = ' + {call});"),
            None => writeln!(script, "mustTrap('{func}({k})', () => {call});"),
        };
    }
    run_node_wasm(&artifact.bytes, &script);
}

// @sace-calls run_hosted_emitted
/// Emits `module` for a hosted `target`, compiles it with the host toolchain and runs
/// `func(k)` for every `k`; `None` when the toolchain is missing.
pub fn emitted(target: EmitTarget, module: &Module, func: &str, width: Width, ks: &[i64]) -> Option<Vec<Option<String>>> {
    assert!(!matches!(target, EmitTarget::Wgsl | EmitTarget::St), "{target:?} is a device target; use the per-case device runners");
    run_hosted_emitted(target, module, func, width == Width::I32, "p113", ks)
}

/// `emitted` compared against `want` (a missing toolchain skips with a message).
pub fn assert_emitted(target: EmitTarget, module: &Module, func: &str, width: Width, want: &Expected) {
    let ks: Vec<i64> = want.iter().map(|(k, _)| *k).collect();
    if let Some(got) = emitted(target, module, func, width, &ks) {
        assert_rows(&format!("{target:?}"), &got, want);
    }
}

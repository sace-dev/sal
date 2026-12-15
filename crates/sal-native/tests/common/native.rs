#![allow(dead_code)]
//! Shared native C-harness builder, cached `libsal_rt.a` staticlib, multi-backend parity
//! runners, and LLVM IR function extractors for `sal-native` integration tests.

use super::{TempDir, lock_and_reset};
use sal_core::ast::Module;
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::find_clang;
use sal_native::{
    JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object,
    compile_module_native, compile_module_object,
};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeOutcome {
    Value(i64),
    Trap,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParityExp {
    V(i64),
    Trap,
    Any,
}

pub type ParityCase = (&'static str, &'static [i64], ParityExp);

/// C11 `int64_t` literal spelling (`i64::MIN` avoids C's unsigned-overflow warning).
pub fn c_lit(v: i64) -> String {
    if v == i64::MIN { "(-9223372036854775807LL - 1)".to_string() } else { format!("{v}LL") }
}

/// Signal-catching C driver dispatching `argv[1]` across `cases`. Traps exit `128 + sig`; when
/// `print_live_allocs` is true, stdout prints `<result> <sal_rt_live_allocations()>`.
pub fn c_harness(cases: &[(&str, &[i64])], print_live_allocs: bool) -> String {
    let mut decls = BTreeMap::new();
    let mut body = String::new();
    for (idx, &(name, args)) in cases.iter().enumerate() {
        decls.insert(name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|&a| c_lit(a)).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    let mut out = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\n",
    );
    if print_live_allocs {
        out.push_str("extern int64_t sal_rt_live_allocations(void);\n");
    }
    for (name, params) in decls {
        let params = if params.is_empty() { "void".to_string() } else { params };
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let print_line = if print_live_allocs {
        "  printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n"
    } else {
        "  printf(\"%lld\\n\", (long long)r);\n"
    };
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap);\n\
         \x20 signal(SIGFPE, on_trap);\n#ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         {print_line}  return 0;\n}}\n"
    );
    out
}

/// Process-cached `libsal_rt.a` static archive and linker flags (built at most once per test binary).
pub fn cached_runtime_staticlib() -> (&'static Path, &'static [String]) {
    static RT: OnceLock<(PathBuf, Vec<String>)> = OnceLock::new();
    let (path, flags) = RT.get_or_init(|| {
        let dir = std::env::temp_dir().join(format!("sal_rt_cache_{}", std::process::id()));
        fs::create_dir_all(&dir).expect("create cached rt dir");
        let archive = dir.join("libsal_rt.a");
        let flags = build_runtime_staticlib(&archive).expect("build cached libsal_rt.a");
        (archive, flags)
    });
    (path.as_path(), flags.as_slice())
}

/// Parse `src` without the checker (for backend-hardening fixtures declaring reserved `sal_rt_*` externs).
pub fn raw_runtime_sal(src: &str) -> Module {
    sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
}

/// Interpret a native test executable's [`Output`] as a returned `i64` or signal trap (`>= 128`).
pub fn parse_native_output(out: &Output, label: &str) -> NativeOutcome {
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return NativeOutcome::Value(text.trim().parse().unwrap_or_else(|_| panic!("{label}: bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => NativeOutcome::Trap,
        other => panic!("{label} crashed ({other:?}): {}", String::from_utf8_lossy(&out.stderr)),
    }
}

/// Execute case `idx` of a compiled C-harness binary `exe`.
pub fn run_native_case(exe: &Path, idx: usize) -> NativeOutcome {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    parse_native_output(&out, &format!("{} case {idx}", exe.display()))
}

/// Write object `bytes` into `dir/{tag}.o`, link with `c_main` (and cached `libsal_rt.a` if
/// `with_rt`), and return the linked executable path.
pub fn link_object(dir: &Path, tag: &str, bytes: &[u8], c_main: &str, with_rt: bool) -> PathBuf {
    let (obj, exe) = (dir.join(format!("{tag}.o")), dir.join(tag));
    fs::write(&obj, bytes).expect("write object");
    if with_rt {
        let (archive, flags) = cached_runtime_staticlib();
        link_c_harness_with_libs(&obj, &[archive], flags, c_main, &exe)
    } else {
        link_c_harness_with_libs(&obj, &[], &[], c_main, &exe)
    }
    .unwrap_or_else(|e| panic!("link {tag}: {e}"));
    exe
}

/// Compile `module` via Cranelift JIT, Cranelift AOT, LLVM `-O3`, and LLVM `-Oz` and assert
/// every case produces the same value or trap across all four backends.
pub fn assert_all_backends_parity(label: &str, module: &Module, cases: &[ParityCase], with_rt: bool) {
    let jit = compile_module_native(module).expect("Cranelift JIT");
    let mut jit_outcomes = Vec::with_capacity(cases.len());
    for (name, args, exp) in cases {
        let got = {
            let _guard = lock_and_reset();
            match jit.call_i64(name, args) {
                Ok(v) => NativeOutcome::Value(v),
                Err(JitError::RuntimeTrap { .. }) => NativeOutcome::Trap,
                Err(e) => panic!("{label}: JIT {name}{args:?}: {e}"),
            }
        };
        match exp {
            ParityExp::V(v) => assert_eq!(got, NativeOutcome::Value(*v), "{label}: JIT {name}{args:?}"),
            ParityExp::Trap => assert_eq!(got, NativeOutcome::Trap, "{label}: JIT {name}{args:?}"),
            ParityExp::Any => {}
        }
        jit_outcomes.push(got);
    }
    if find_clang().is_none() {
        eprintln!("skipping `{label}` native AOT/LLVM checks: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let pairs: Vec<(&str, &[i64])> = cases.iter().map(|&(n, a, _)| (n, a)).collect();
    let c_main = c_harness(&pairs, false);
    let objects = [
        ("cranelift_aot", compile_module_object(module).expect("Cranelift AOT").object_bytes),
        (
            "llvm_o3",
            compile_module_llvm_object(module, &LlvmBuildOptions { opt: LlvmOptLevel::O3, ..LlvmBuildOptions::default() })
                .unwrap_or_else(|e| panic!("{label}: LLVM O3: {e}"))
                .object_bytes,
        ),
        (
            "llvm_oz",
            compile_module_llvm_object(module, &LlvmBuildOptions { opt: LlvmOptLevel::Oz, ..LlvmBuildOptions::default() })
                .unwrap_or_else(|e| panic!("{label}: LLVM Oz: {e}"))
                .object_bytes,
        ),
    ];
    for (tag, bytes) in objects {
        let exe = link_object(dir.path(), tag, &bytes, &c_main, with_rt);
        for (idx, ((name, args, _), want)) in cases.iter().zip(&jit_outcomes).enumerate() {
            assert_eq!(run_native_case(&exe, idx), *want, "{label}: {tag} {name}{args:?} diverged from JIT");
        }
    }
}

/// Compile `module` with LLVM `-O3` and `-Oz` (optionally tree-shaken to `entries`) and pin every case.
pub fn run_llvm_o3_oz_cases(
    label: &str,
    module: &Module,
    entries: Option<Vec<String>>,
    cases: &[ParityCase],
    with_rt: bool,
) {
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let pairs: Vec<(&str, &[i64])> = cases.iter().map(|&(n, a, _)| (n, a)).collect();
    let c_main = c_harness(&pairs, false);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: entries.clone(), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let exe = link_object(dir.path(), &format!("{opt:?}"), &art.object_bytes, &c_main, with_rt);
        for (idx, (name, args, exp)) in cases.iter().enumerate() {
            let got = run_native_case(&exe, idx);
            match exp {
                ParityExp::V(v) => assert_eq!(got, NativeOutcome::Value(*v), "{label}: {opt:?} {name}{args:?}"),
                ParityExp::Trap => assert_eq!(got, NativeOutcome::Trap, "{label}: {opt:?} {name}{args:?}"),
                ParityExp::Any => {}
            }
        }
    }
}

/// Slice of `define ... @"<name>"(...) { ... }` in LLVM `ir` (exact symbol match).
pub fn fn_ir_exact<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    let start = ir
        .lines()
        .scan(0usize, |pos, line| {
            let at = *pos;
            *pos += line.len() + 1;
            Some((at, line))
        })
        .find(|(_, line)| line.starts_with("define ") && line.contains(&head))
        .map(|(at, _)| at)
        .unwrap_or_else(|| panic!("no definition of `{name}` in:\n{ir}"));
    let len = ir[start..].find("\n}\n").map_or(ir.len() - start, |end| end + 3);
    &ir[start..start + len]
}

/// Slice of the implementation body of `name` in LLVM `ir`, preferring `.sal.body.<name>` when
/// `name` has a checked C entry wrapper.
pub fn fn_ir_body<'a>(ir: &'a str, name: &str) -> &'a str {
    let body = format!(".sal.body.{name}");
    if ir.contains(&format!("@\"{body}\"(")) {
        fn_ir_exact(ir, &body)
    } else {
        fn_ir_exact(ir, name)
    }
}

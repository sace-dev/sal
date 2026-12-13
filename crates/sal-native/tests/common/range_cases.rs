//! Native case runner shared by the LLVM range tests: each case runs on the Cranelift JIT and
//! on LLVM `-O3` / `-Oz` objects linked into a C harness (a trap is a signal exit).

use super::{TempDir, check_sal, lock_and_reset};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::find_clang;
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native};
use std::fmt::Write as _;
use std::fs;
use std::process::Command;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RangeOutcome {
    V(i64),
    Trap,
}

pub type RangeCase = (&'static str, &'static [i64], RangeOutcome);

pub fn range_c_harness(cases: &[RangeCase]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in cases.iter().enumerate() {
        decls.insert(*name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|a| if *a == i64::MIN { "INT64_MIN".to_string() } else { format!("{a}LL") }).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    let mut out = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\n",
    );
    for (name, params) in decls {
        let params = if params.is_empty() { "void".to_string() } else { params };
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap);\n\
         \x20 signal(SIGFPE, on_trap);\n#ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n\
         \x20 int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld\\n\", (long long)r);\n  return 0;\n}}\n"
    );
    out
}

pub fn range_run_native(exe: &std::path::Path, idx: usize) -> RangeOutcome {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return RangeOutcome::V(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => RangeOutcome::Trap,
        other => panic!("{} case {idx} crashed ({other:?}): {}", exe.display(), String::from_utf8_lossy(&out.stderr)),
    }
}

/// Check every case on the Cranelift JIT, then on native LLVM `-O3` / `-Oz` builds.
pub fn range_check_cases(label: &str, src: &str, cases: &[RangeCase]) {
    let module = check_sal(src);
    let jit = compile_module_native(&module).expect("Cranelift JIT");
    for (name, args, expected) in cases {
        let _guard = lock_and_reset();
        let got = match jit.call_i64(name, args) {
            Ok(v) => RangeOutcome::V(v),
            Err(JitError::RuntimeTrap { .. }) => RangeOutcome::Trap,
            Err(e) => panic!("{label}/{name}({args:?}) JIT error: {e}"),
        };
        assert_eq!(&got, expected, "{label}/{name}({args:?}): JIT");
    }
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let c_main = range_c_harness(cases);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() })
            .unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        let archive = dir.path().join("libsal_rt.a");
        let (libs, flags) = if art.needs_sal_runtime() {
            (vec![archive.as_path()], build_runtime_staticlib(&archive).expect("build libsal_rt.a"))
        } else {
            (Vec::new(), Vec::new())
        };
        link_c_harness_with_libs(&obj, &libs, &flags, &c_main, &exe).unwrap_or_else(|e| panic!("link {label}/{opt:?}: {e}"));
        for (idx, (name, args, expected)) in cases.iter().enumerate() {
            assert_eq!(range_run_native(&exe, idx), *expected, "{label}: {opt:?} {name}{args:?}");
        }
    }
}

/// The IR text of `define ... @"name"(...) { ... }`.
pub fn range_fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    // Check the implementation, not a forwarding C entry.
    let body = format!("@\".sal.body.{name}\"(");
    let head = if ir.contains(&body) { body } else { format!("@\"{name}\"(") };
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

/// The fast loop copy of a versioned `for`: from its `forfast` block to the `forchecked` block.
pub fn range_fast_copy(f: &str) -> &str {
    let start = f.find("\nforfast").unwrap_or_else(|| panic!("no fast copy:\n{f}"));
    let end = f.find("\nforchecked").unwrap_or_else(|| panic!("no checked copy:\n{f}"));
    &f[start..end]
}

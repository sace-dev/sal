#![allow(dead_code)]

use super::native::{NativeOutcome, c_harness, fn_ir_body, link_object, run_native_case};
use super::{TempDir, check_sal, lock_and_reset};
use sal_native::llvm::find_clang;
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RangeOutcome {
    V(i64),
    Trap,
}

pub type RangeCase = (&'static str, &'static [i64], RangeOutcome);

pub fn range_c_harness(cases: &[RangeCase]) -> String {
    let pairs: Vec<(&str, &[i64])> = cases.iter().map(|&(n, a, _)| (n, a)).collect();
    c_harness(&pairs, false)
}

pub fn range_run_native(exe: &std::path::Path, idx: usize) -> RangeOutcome {
    match run_native_case(exe, idx) {
        NativeOutcome::Value(v) => RangeOutcome::V(v),
        NativeOutcome::Trap => RangeOutcome::Trap,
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
        let exe = link_object(dir.path(), &format!("{opt:?}"), &art.object_bytes, &c_main, art.needs_sal_runtime());
        for (idx, (name, args, expected)) in cases.iter().enumerate() {
            assert_eq!(range_run_native(&exe, idx), *expected, "{label}: {opt:?} {name}{args:?}");
        }
    }
}

/// The IR text of `define ... @"name"(...) { ... }` (preferring `.sal.body.<name>` if present).
pub fn range_fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    fn_ir_body(ir, name)
}

/// The fast loop copy of a versioned `for`: from its `forfast` block to the `forchecked` block.
pub fn range_fast_copy(f: &str) -> &str {
    let start = f.find("\nforfast").unwrap_or_else(|| panic!("no fast copy:\n{f}"));
    let end = f.find("\nforchecked").unwrap_or_else(|| panic!("no checked copy:\n{f}"));
    &f[start..end]
}

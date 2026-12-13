//! Small-aggregate SSA returns for `internal` LLVM helpers.
//!
//! With `--entry`, every non-exported helper returning a plain 1..=16-byte record or choice
//! returns by value with no `sret` pointer, as a typed struct of its scalar lanes (`Pair` ->
//! `{ i64, i64 }`, the 2-byte `Option<Bool>` -> `{ i8, i8 }`, `Policy` -> `{ i8, i64 }`, the
//! one-lane `Meters` -> bare `i64`) built with `insertvalue` and unpacked with `extractvalue`;
//! larger aggregates and every exported function keep the `sret` C ABI.
//! Execution (LLVM `-O3` / `-Oz`) is pinned against the Cranelift JIT, including structural
//! `==` on choices whose dead payload words differ, nested choices, and closure calls.

mod common;

use common::{TempDir, check_sal, lock_and_reset};
use sal_native::aot::link_c_harness_with_libs;
use sal_native::llvm::find_clang;
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, emit_module_llvm_ir};
use std::fmt::Write as _;
use std::fs;
use std::process::Command;

const SMALL_RET_SAL: &str = "\
record Pair\n  a: Int\n  b: Int\nend\n\
record Meters\n  v: Int\nend\n\
choice Policy\n  Deny\n  Allow(level: Int)\nend\n\
choice Outer\n  Empty\n  Wrap(p: Policy)\nend\n\
function mkPair(x: Int) returns Pair\n  return Pair(a: x, b: x * 2)\nend\n\
function mkMeters(x: Int) returns Meters\n  return Meters(v: x + 1)\nend\n\
function pickFlag(x: Int) returns Option<Bool>\n  if x > 0\n    return Some(x > 10)\n  end\n  return None\nend\n\
function policyFor(x: Int) returns Policy\n  if x < 0\n    return Deny\n  end\n  return Allow(level: x)\nend\n\
function forward(x: Int) returns Policy\n  return policyFor(x - 1)\nend\n\
function wrapPolicy(x: Int) returns Outer\n  if x == 0\n    return Empty\n  end\n  return Wrap(p: policyFor(x))\nend\n\
function makePairer(k: Int) returns Fn(Int) returns Pair\n  return function(x: Int) returns Pair do\n    return Pair(a: x + k, b: k)\n  end\nend\n\
function flagCode(f: Option<Bool>) returns Int\n  return match f\n    case Some(b)\n      if b\n        2\n      else\n        1\n      end\n    case None\n      0\n  end\nend\n\
function pubPair(x: Int) returns Pair\n  return mkPair(x + 1)\nend\n\
function entryMain(x: Int) returns Int\n  let p = mkPair(x)\n  let m = mkMeters(x)\n  let f = flagCode(pickFlag(x))\n  let q = policyFor(x)\n\
  let same = if forward(x + 1) == q\n    1\n  else\n    0\n  end\n\
  let deny = if policyFor(0 - x - 1) == policyFor(0 - x - 2)\n    1\n  else\n    0\n  end\n\
  let lvl = match wrapPolicy(x)\n    case Empty\n      -1\n    case Wrap(inner)\n      match inner\n        case Deny\n          -2\n        case Allow(level)\n          level\n      end\n  end\n\
  let r = makePairer(3)(x)\n\
  return p.a + p.b * 10 + m.v * 100 + f * 1000 + same * 10000 + deny * 20000 + lvl * 100000 + r.a * 10000000 + r.b\nend\n";

/// The `define ...` header line of `name` in `ir`.
fn ssa_define_line<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    ir.lines()
        .find(|l| l.starts_with("define ") && l.contains(&head))
        .unwrap_or_else(|| panic!("no definition of `{name}` in:\n{ir}"))
}

#[test]
fn internal_small_aggregates_return_by_ssa_and_exported_abi_is_unchanged() {
    let module = check_sal(SMALL_RET_SAL);
    let ir = emit_module_llvm_ir(&module, Some(&["entryMain", "pubPair"])).expect("emit with --entry");
    for (name, ty) in [("mkPair", "{ i64, i64 }"), ("mkMeters", "i64"), ("pickFlag", "{ i8, i8 }"), ("policyFor", "{ i8, i64 }"), ("forward", "{ i8, i64 }")] {
        let line = ssa_define_line(&ir, name);
        assert_eq!(line, format!("define internal {ty} @\"{name}\"(i64 %p0) alwaysinline #0 {{"), "{name} must return by SSA");
        assert!(ir.contains(&format!("call {ty} @\"{name}\"(i64 ")), "{name} call site must take the SSA result:\n{ir}");
    }
    let outer = ssa_define_line(&ir, "wrapPolicy");
    assert!(outer.starts_with("define internal i64 ") && outer.contains("dereferenceable(24) %sret"), "24-byte Outer keeps sret: {outer}");
    assert_eq!(
        ssa_define_line(&ir, "pubPair"),
        "define i64 @\"pubPair\"(i64 %p0, ptr noalias nocapture nonnull dereferenceable(16) %sret) #0 {",
        "exported functions keep the sret C ABI"
    );
    assert_eq!(ssa_define_line(&ir, "entryMain"), "define i64 @\"entryMain\"(i64 %p0) #0 {");
    assert!(ir.contains("ret { i64, i64 } %") && ir.contains("insertvalue { i8, i8 } ") && ir.contains("extractvalue { i8, i64 } "), "{ir}");
    for packed in ["store { i64, i64 }", "load { i64, i64 }", "call i64 @\"pickFlag\""] {
        assert!(!ir.contains(packed), "typed lanes, not packed words (`{packed}`):\n{ir}");
    }
    let no_entry = emit_module_llvm_ir(&module, None).expect("emit without --entry");
    assert!(ssa_define_line(&no_entry, "mkPair").contains("%sret"), "without --entry nothing is internal");
    assert!(!no_entry.contains("{ i64, i64 }") && !no_entry.contains("insertvalue"), "no SSA aggregate returns without --entry");
}

fn ssa_run(exe: &std::path::Path, idx: usize) -> Option<i64> {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Some(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => None,
        other => panic!("case {idx} crashed ({other:?}): {}", String::from_utf8_lossy(&out.stderr)),
    }
}

#[test]
fn small_ssa_returns_match_the_jit_including_equality_nesting_and_closures() {
    let module = check_sal(SMALL_RET_SAL);
    let args: [i64; 8] = [-5, 0, 1, 7, 11, 42, i64::MAX / 4, i64::MAX];
    let jit = compile_module_native(&module).expect("Cranelift JIT");
    let expected: Vec<Option<i64>> = args
        .iter()
        .map(|a| {
            let _guard = lock_and_reset();
            match jit.call_i64("entryMain", &[*a]) {
                Ok(v) => Some(v),
                Err(JitError::RuntimeTrap { .. }) => None,
                Err(e) => panic!("entryMain({a}) JIT error: {e}"),
            }
        })
        .collect();
    assert_eq!(expected[3], Some(7 + 140 + 800 + 1000 + 10_000 + 20_000 + 700_000 + 100_000_000 + 3), "JIT reference for x = 7");
    assert_eq!(expected[7], None, "Int::MAX must overflow in `x * 2`");
    if find_clang().is_none() {
        eprintln!("skipping small SSA return execution: no clang found");
        return;
    }
    let mut c_main = String::from(
        "#include <signal.h>\n#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n\
         static void on_trap(int sig) { _Exit(128 + sig); }\nextern int64_t entryMain(int64_t);\n\
         int main(int argc, char **argv) {\n  signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);\n\
         #ifdef SIGTRAP\n  signal(SIGTRAP, on_trap);\n#endif\n  int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {\n",
    );
    for (idx, a) in args.iter().enumerate() {
        let _ = writeln!(c_main, "    case {idx}: r = entryMain({a}LL); break;");
    }
    c_main.push_str("    default: return 99;\n  }\n  printf(\"%lld\\n\", (long long)r);\n  return 0;\n}\n");
    let dir = TempDir::new("llvm_small_ret");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: Some(vec!["entryMain".to_string(), "pubPair".to_string()]), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).unwrap_or_else(|e| panic!("LLVM {opt:?}: {e}"));
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[], &[], &c_main, &exe).unwrap_or_else(|e| panic!("link {opt:?}: {e}\n{}", art.ir));
        for (idx, a) in args.iter().enumerate() {
            assert_eq!(ssa_run(&exe, idx), expected[idx], "{opt:?} entryMain({a})");
        }
    }
}

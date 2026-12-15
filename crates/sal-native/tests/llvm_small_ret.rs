//! Small-aggregate SSA returns for `internal` LLVM helpers.
//!
//! With `--entry`, every non-exported helper returning a plain 1..=16-byte record or choice
//! returns by value with no `sret` pointer, as a typed struct of its scalar lanes (`Pair` ->
//! `{ i64, i64 }`, the 2-byte `Option<Bool>` -> `{ i8, i8 }`, `Policy` -> `{ i8, i64 }`, the
//! one-lane `Meters` -> bare `i64`) built with `insertvalue` and unpacked with `extractvalue`;
//! large or incompatible wide aggregates and every exported function keep the `sret` C ABI.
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
    assert!(outer.starts_with("define internal { i8, i8, i64 } "), "{outer}");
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
    assert!(ssa_define_line(&no_entry, "mkPair").contains("%sret"), "without --entry every user function is exported");
    // Only synthesized helpers (`__sal_closure_0`) stay `internal` without --entry (never exported).
    let ssa: Vec<&str> = no_entry.lines().filter(|l| l.starts_with("define internal {")).collect();
    assert!(!ssa.is_empty() && ssa.iter().all(|l| l.contains("@\"__sal_")), "no user SSA returns without --entry:\n{no_entry}");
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

const WIDE: &str = r"
record Ring
  capacity: UInt64
  oldest: UInt64
  next: UInt64
end
record Stamps
  first: UInt128
  last: UInt128
end
record Four
  a: UInt64
  b: UInt64
  c: UInt64
  d: UInt64
end
function stampMax(a: Option<UInt128>, b: Option<UInt128>) returns Option<UInt128>
  return match a
    case None
      b
    case Some(x)
      match b
        case None
          a
        case Some(y)
          if x > y
            a
          else
            b
          end
      end
  end
end
function settleStamps(x: UInt128) returns Stamps
  return Stamps(first: x, last: x)
end
function ringPush(x: UInt64) returns Ring
  return Ring(capacity: x, oldest: x, next: x)
end
function fourWords(x: UInt64) returns Four
  return Four(a: x, b: x, c: x, d: x)
end
function benchSummary(a: Option<UInt128>, b: Option<UInt128>, n: Int) returns Option<UInt128>
  var acc = a
  for i in 0..n
    acc = stampMax(acc, b)
  end
  return acc
end
function wide(x: UInt64) returns Stamps
  return settleStamps(ringPush(fourWords(x).a).next as UInt128)
end
";

#[test]
fn wide_returns_keep_c_boundary() {
    let module = check_sal(WIDE);
    let ir = emit_module_llvm_ir(&module, Some(&["benchSummary", "wide"])).expect("IR");
    for (name, ty) in [("stampMax", "{ i8, i128 }"), ("settleStamps", "{ i128, i128 }"), ("ringPush", "{ i64, i64, i64 }")] {
        assert!(ssa_define_line(&ir, name).starts_with(&format!("define internal {ty} ")), "{ir}");
        assert!(ir.contains(&format!("call {ty} @\"{name}\"(")), "{ir}");
    }
    for name in ["benchSummary", "wide", "fourWords"] {
        assert!(ssa_define_line(&ir, name).contains(" %sret)"), "{ir}");
    }
    assert!(ir.contains("alloca [32 x i8], align 16"));
    if Command::new("clang").arg("--version").output().is_err() { return; }
    let dir = TempDir::new("wide_returns");
    fs::write(dir.path().join("wide.ll"), ir).expect("IR");
    fs::write(dir.path().join("test.c"), r"
#include <stdint.h>
typedef unsigned __int128 U;
typedef struct { uint8_t tag; U value; } Opt;
extern int64_t benchSummary(const Opt *, const Opt *, int64_t, Opt *);
extern int64_t wide(uint64_t, U *);
int main(void) {
    Opt a = {0, ~(U)0}, b = {1, (U)1 << 110}, out = {0};
    U stamps[2];
    wide(42, stamps);
    if (stamps[0] != 42 || stamps[1] != 42) return 1;
    benchSummary(&a, &b, 5, &out);
    if (out.tag != 1 || out.value != b.value) return 2;
    benchSummary(&b, &a, 5, &out);
    if (out.tag != 1 || out.value != b.value) return 3;
    Opt other = a;
    benchSummary(&a, &other, 5, &out);
    return out.tag != 0 || out.value != 0;
}
").expect("harness");
    for opt in ["-O3", "-Oz"] {
        let status = Command::new("clang").current_dir(dir.path())
            .args([opt, "wide.ll", "test.c", "-fsanitize=undefined,alignment", "-fno-sanitize-recover=all", "-o", "check"])
            .status().expect("clang");
        assert!(status.success());
        let status = Command::new(dir.path().join("check")).status().expect("run");
        assert!(status.success(), "{opt} {status}");
    }
}

//! Speculation must preserve untaken traps across all native backends.

mod backend_parity;

use backend_parity::{checked, temp_dir};
use sal_codegen::aot::link_c_harness_with_libs;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native};
use std::process::Command;

const SELECT: &str = "
function boolFromByte(byte: UInt8) returns Option<Bool>
  if byte <= 1
    return Some(byte == 1)
  end
  return None
end
function boolToByte(b: Bool) returns Int
  if b
    return 1
  end
  return 0
end
function oracleTag(byte: UInt8) returns Int
  let tag = boolFromByte(byte)
  if isNone(tag)
    return 2
  end
  return boolToByte(unwrapOr(tag, false))
end
function latch(cur: Option<UInt64>, x: UInt64) returns Option<UInt64>
  if isSome(cur)
    return cur
  end
  return Some(x)
end
function pick(x: Int) returns Int
  var out = 0
  if x > 0
    out = x
  else
    out = 1
  end
  return out
end
function hot(n: Int, b: UInt8) returns Int
  var total = 0
  for i in 0..n
    total = total + oracleTag(b)
  end
  return total
end
function latched(n: Int, x: UInt64) returns UInt64
  var cur: Option<UInt64> = None
  for i in 0..n
    cur = latch(cur, x)
  end
  return unwrapOr(cur, 0)
end
";

fn body<'a>(ir: &'a str, name: &str) -> &'a str {
    let signature = format!("@\"{name}\"(");
    ir.split("define ").find(|f| f.lines().next().is_some_and(|l| l.contains(&signature))).expect("function")
}

#[test]
fn option_loops() {
    if find_clang().is_none() { return; }
    let module = checked(SELECT);
    let art = compile_module_llvm_object(&module, &LlvmBuildOptions::default()).expect("LLVM");
    let dir = temp_dir("select");
    let obj = dir.join("loops.o");
    std::fs::write(&obj, art.object_bytes).expect("write object");
    if cfg!(all(target_arch = "x86_64", target_os = "linux")) {
        let dump = Command::new("objdump").arg("-d").arg(&obj).output().expect("objdump");
        assert!(dump.status.success());
        let asm = String::from_utf8(dump.stdout).expect("assembly");

        for name in ["boolFromByte", "oracleTag", "latched"] {
            let code = asm.split(&format!("<{name}>:")).nth(1).expect("symbol").split("\n\n").next().expect("instructions");
            assert!(!code.contains("\tj"), "{code}");
        }
    }
    let exe = dir.join("loops");
    link_c_harness_with_libs(&obj, &[], &[], LOOPS_C, &exe).expect("link");
    assert!(Command::new(exe).status().expect("loops").success());
    let _ = std::fs::remove_dir_all(dir);
    for name in [".sal.body.boolFromByte", ".sal.body.boolToByte", ".sal.body.latch", "pick"] {
        let f = body(&art.ir, name);
        let lanes = if matches!(name, ".sal.body.boolToByte" | "pick") { 1 } else { 2 };
        assert!(f.matches("select i1").count() >= lanes && !f.contains("br i1") && !f.contains("switch "), "{f}");
    }
}

const LOOPS_C: &str = r"
#include <stdint.h>
extern int64_t hot(int64_t, uint8_t);
extern uint64_t latched(int64_t, uint64_t);
int main(void) {
  for (int i = 0; i < 256; i++)
    if (hot(7, i) != 7 * (i < 2 ? i : 2)) return 1;
  return latched(0, 42) != 0 || latched(7, UINT64_MAX) != UINT64_MAX;
}
";

const GUARDS: &str = "
function quotient(d: Int) returns Int
  if d != 0
    return 100 / d
  end
  return 0
end
function inc(x: Int) returns Int
  if x < 9223372036854775807
    return x + 1
  end
  return 0
end
function lookup(ok: Int, i: Int) returns Int
  let a = [42, 41]
  var v = 0
  if ok != 0
    v = arrayGet(a, i)
  else
    v = 0
  end
  return v
end
function doomed(a: Int) returns Int
  let zero = 0
  if a != 0
    return 100 / zero
  end
  return 42
end
";

const GUARDS_C: &str = r"
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>
extern int64_t quotient(int64_t), inc(int64_t), lookup(int64_t, int64_t), doomed(int64_t);
static void trapped(int sig) { _Exit(sig == SIGABRT ? 77 : 1); }
int main(int argc, char **argv) {
  if (argc > 1) {
    signal(SIGABRT, trapped);
    return doomed(1);
  }
  return quotient(0) || quotient(4) != 25 || inc(INT64_MAX) || inc(1) != 2
      || lookup(0, 99) || lookup(1, 0) != 42 || doomed(0) != 42;
}
";

#[test]
fn traps_stay_conditional() {
    // The checker rejects literal 100 / 0; bind the same zero to exercise runtime lowering.
    let module = checked(GUARDS);
    let jit = compile_module_native(&module).expect("JIT");
    assert_eq!(jit.call_i64("quotient", &[0]).ok(), Some(0));
    assert_eq!(jit.call_i64("inc", &[i64::MAX]).ok(), Some(0));
    assert_eq!(jit.call_i64("lookup", &[0, 99]).ok(), Some(0));
    assert_eq!(jit.call_i64("doomed", &[0]).ok(), Some(42));
    assert!(jit.call_i64("doomed", &[1]).is_err());
    if find_clang().is_none() { return; }
    let dir = temp_dir("guarded");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).expect("LLVM");
        let inc = body(&art.ir, "inc");
        assert!(inc.contains("select i1") && inc.contains("add i64") && !inc.contains("br i1"), "{inc}");
        for name in ["quotient", "lookup", "doomed"] {
            let f = body(&art.ir, name);
            assert!(f.contains("label %then"), "{f}");
        }
        let obj = dir.join("guards.o");
        let exe = dir.join("guards");
        std::fs::write(&obj, art.object_bytes).expect("object");
        link_c_harness_with_libs(&obj, &[], &[], GUARDS_C, &exe).expect("link");
        assert!(Command::new(&exe).status().expect("safe").success());
        assert_eq!(Command::new(&exe).arg("trap").status().expect("trap").code(), Some(77));
    }
    let _ = std::fs::remove_dir_all(dir);
}

const READ: &str = "
function readAt(s: Slice<Int>, i: Int) returns Int
  requires i >= 0
  requires i < sliceLength(s)
  return sliceGet(s, i)
end
";

#[test]
fn signed_slice_bounds() {
    if !backend_parity::lean_available() { eprintln!("no Lean toolchain"); return; }
    let dir = temp_dir("slice-facts");
    let src = dir.join("read.sal");
    let facts = dir.join("proofs");
    std::fs::write(&src, READ).expect("source");
    let sal = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
            .env("SAL_CACHE_KEY_FILE", dir.join("key")).args(args).output().expect("sal");
        let stdout = String::from_utf8(out.stdout).expect("stdout");
        let stderr = String::from_utf8(out.stderr).expect("stderr");
        assert!(out.status.success(), "{stdout}\n{stderr}");
        (stdout, stderr)
    };
    let (report, _) = sal(&["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "proofs", "read.sal"]);
    assert!(report.lines().any(|l| l.contains("SliceBounds") && l.contains("PROVED  kernel")), "{report}");
    let emit = || sal(&["emit", "llvm", "--entry", "readAt", "--proofs", "proofs", "read.sal"]);
    let (ir, note) = emit();
    assert!(note.contains("readAt: 1 body check(s)"), "{note}");
    let f = body(&ir, ".sal.body.readAt");
    assert!(!f.contains("icmp uge i64"), "{f}");
    let entry = body(&ir, "readAt");
    assert!(entry.contains("1152921504606846975") && entry.contains("icmp eq i64"), "{entry}");
    assert!(!f.contains("1152921504606846975") && !f.contains("icmp eq ptr"), "{f}");
    std::fs::write(&src, READ.replace("sliceGet(s, i)", "sliceGet(s, 9)")).expect("stale");
    assert!(emit().0.contains("icmp uge i64"));
    std::fs::write(&src, READ).expect("source");
    let forged = std::fs::read_to_string(&facts).expect("facts").replacen("certified", "smt", 1);
    std::fs::write(&facts, forged).expect("tamper");
    let (unsigned, note) = emit();
    assert!(note.contains("facts signature verification failed"), "{note}");
    assert!(unsigned.contains("icmp uge i64"));
    let _ = std::fs::remove_dir_all(dir);
}

const SLICES: &str = "
function getAt(s: Slice<Int>, i: Int) returns Int
  return sliceGet(s, i)
end
function putAt(edit s: Slice<Int>, i: Int) returns Unit
  sliceSet(edit s, i, 42)
end
";

const SLICES_C: &str = r"
#include <stdint.h>
#include <signal.h>
#include <stdlib.h>
struct view { int64_t *base; int64_t len, list; };
extern int64_t getAt(struct view *, int64_t);
extern void putAt(struct view *, int64_t);
static void trapped(int sig) { _Exit(sig == SIGABRT ? 77 : 1); }
int main(int argc, char **argv) {
  int64_t data[] = {1, 2, 3};
  struct view v = {data + 1, 1, 0};
  int64_t i = 0;
  if (argc != 3) return 1;
  signal(SIGABRT, trapped);
  switch (atoi(argv[2])) {
    case 0: putAt(&v, 0); return getAt(&v, 0) != 42;
    case 1: i = -1; break;
    case 2: i = 1; break;
    case 3: v.len = -1; break;
    case 4: v.list = 1; break;
    case 5: v.base = NULL; break;
  }
  if (atoi(argv[1])) putAt(&v, i); else getAt(&v, i);
  return 1;
}
";

#[test]
fn uncertified_slice_access_traps() {
    if find_clang().is_none() { return; }
    let dir = temp_dir("unchecked-slice");
    let obj = dir.join("slice.o");
    let exe = dir.join("slice");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&checked(SLICES), &options).expect("LLVM");
        for name in [".sal.body.getAt", ".sal.body.putAt"] {
            assert!(body(&art.ir, name).contains("icmp uge i64"));
        }
        std::fs::write(&obj, art.object_bytes).expect("object");
        link_c_harness_with_libs(&obj, &[], &[], SLICES_C, &exe).expect("link");
        for write in ["0", "1"] {
            for case in 0..=5 {
                let status = Command::new(&exe).arg(write).arg(case.to_string()).status().expect("run");
                assert_eq!(status.code(), Some(if case == 0 { 0 } else { 77 }), "{opt:?}, write={write}, case={case}");
            }
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

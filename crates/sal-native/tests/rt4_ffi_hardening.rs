//! Red-team #4 FFI hardening: values that reach SAL through *memory* from C.
//!
//! - `Bool` bytes a C caller or extern stores in a record field, an `Array<Bool>` element, an
//!   exported `edit b: Bool` slot, an extern-filled `edit` record or an extern `sret` record are
//!   canonicalized (`!= 0`) on every load, so `if r.b`, `r.b == true`, `not r.b`, `match r.b`
//!   and record `==` all agree for bytes `2` / `255` (LLVM `-O3` / `-Oz` and Cranelift AOT), and
//!   an exhaustive `Bool` `match` never reaches `unreachable`.
//! - A foreign `Slice` whose `len` word is negative traps on `sliceGet` instead of passing the
//!   unsigned index compare and reading adjacent stack memory, on the zero-runtime and the
//!   list-enabled slice paths alike.

mod common;

use common::{TempDir, check_sal};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_object, emit_module_llvm_ir};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BOOL_SAL: &str = "record RB\n  b: Bool\n  n: Int\nend\n\
extern function c_fill(edit r: RB, x: Int) effects [ffi]\nextern function c_make(x: Int) returns RB effects [ffi]\n\
function eqTrue(r: RB) returns Int\n  if r.b == true\n    return 1\n  end\n  return 0\nend\n\
function ifTrue(r: RB) returns Int\n  if r.b\n    return 1\n  end\n  return 0\nend\n\
function notB(r: RB) returns Int\n  if not r.b == false\n    return 1\n  end\n  return 0\nend\n\
function eqTwo(r: RB, s: RB) returns Int\n  if r.b == s.b\n    return 1\n  end\n  return 0\nend\n\
function matchB(r: RB) returns Int\n  match r.b\n    case true\n      return 1\n    case false\n      return 0\n  end\nend\n\
function recEq(r: RB) returns Int\n  if r == RB(b: true, n: 7)\n    return 1\n  end\n  return 0\nend\n\
function editEq(edit b: Bool) returns Int\n  if b == true\n    return 1\n  end\n  return 0\nend\n\
function editMatch(edit b: Bool) returns Int\n  match b\n    case true\n      return 1\n    case false\n      return 0\n  end\nend\n\
function arrEq(a: Array<Bool, 2>) returns Int\n  if arrayGet(a, 1) == true\n    return 1\n  end\n  return 0\nend\n\
function arrMatch(a: Array<Bool, 2>) returns Int\n  match arrayGet(a, 1)\n    case true\n      return 1\n    case false\n      return 0\n  end\nend\n\
function fillEq(x: Int) returns Int effects [ffi]\n  var r = RB(b: false, n: 0)\n  c_fill(edit r, x)\n  if r.b == true\n    return 1\n  end\n  return 0\nend\n\
function fillMatch(x: Int) returns Int effects [ffi]\n  var r = RB(b: false, n: 0)\n  c_fill(edit r, x)\n  match r.b\n    case true\n      return 1\n    case false\n      return 0\n  end\nend\n\
function makeEq(x: Int) returns Int effects [ffi]\n  let r = c_make(x)\n  if r.b == true\n    return 1\n  end\n  return 0\nend\n\
function makeRec(x: Int) returns Int effects [ffi]\n  let r = c_make(x)\n  if r == RB(b: true, n: 9)\n    return 1\n  end\n  return 0\nend\n\
function makeNot(x: Int) returns Int effects [ffi]\n  let r = c_make(x)\n  if not r.b == false\n    return 1\n  end\n  return 0\nend\n";

const BOOL_C: &str = r#"#include <stdint.h>
#include <stdio.h>
#include <string.h>
typedef struct { uint8_t b; int64_t n; } RB;
extern int64_t eqTrue(const RB *), ifTrue(const RB *), notB(const RB *), eqTwo(const RB *, const RB *);
extern int64_t matchB(const RB *), recEq(const RB *), editEq(uint8_t *), editMatch(uint8_t *);
extern int64_t arrEq(const uint8_t *), arrMatch(const uint8_t *);
extern int64_t fillEq(int64_t), fillMatch(int64_t), makeEq(int64_t), makeRec(int64_t), makeNot(int64_t);
void c_fill(RB *r, int64_t x) { r->b = (uint8_t)x; r->n = 5; }
void c_make(int64_t x, RB *out) { memset(out, 0, sizeof *out); out->b = (uint8_t)x; out->n = 9; }
int main(void) {
  volatile int64_t bytes[] = {1, 2, 255};
  for (int i = 0; i < 3; i++) {
    int64_t w = bytes[i];
    RB r = {(uint8_t)w, 7}, one = {1, 7};
    uint8_t e1 = (uint8_t)w, e2 = (uint8_t)w, arr[2] = {0, (uint8_t)w};
    printf("%lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld %lld\n",
      (long long)eqTrue(&r), (long long)ifTrue(&r), (long long)notB(&r), (long long)eqTwo(&r, &one),
      (long long)matchB(&r), (long long)recEq(&r), (long long)editEq(&e1), (long long)editMatch(&e2),
      (long long)arrEq(arr), (long long)arrMatch(arr), (long long)fillEq(w), (long long)fillMatch(w),
      (long long)makeEq(w), (long long)makeRec(w), (long long)makeNot(w));
  }
  return 0;
}
"#;

/// Every probe of a `true` byte (1, 2 or 255) answers `1`.
const ALL_TRUE: &str = "1 1 1 1 1 1 1 1 1 1 1 1 1 1 1";

/// `sliceGet` over a foreign view. `LIST_TAIL` makes the module slice a `List`, which switches
/// LLVM to the list-enabled `sliceGet` path (array branch plus `sal_rt_list_get` fallback).
const SLICE_SAL: &str = "function getS(s: Slice<Int>, i: Int) returns Int\n  return sliceGet(s, i)\nend\n";

const LIST_TAIL: &str = "function listSum(n: Int) returns Int\n  effects [alloc]\ndo\n  let xs: List<Int> = listNew()\n  for i in 0..n\n    let _ = listPush(xs, i)\n  end\n  let s = asSlice(xs)\n  return sliceGet(s, 0)\nend\n";

const SLICE_C: &str = r#"#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct view { const int64_t *base; int64_t len; int64_t list; };
extern int64_t getS(const struct view *, int64_t);
static void on_trap(int sig) { _Exit(128 + sig); }
int main(int argc, char **argv) {
  signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGTRAP, on_trap);
  volatile int64_t secret[4] = {0x5EC12E7, 0x5EC12E7, 0x5EC12E7, 0x5EC12E7};
  int64_t arr[2] = {11, 22};
  struct view ok = {arr, 2, 0}, neg = {arr, -1, 0};
  (void)secret;
  switch (argc > 1 ? atoi(argv[1]) : 0) {
    case 0: printf("%lld\n", (long long)getS(&ok, 1)); return 0;
    case 1: printf("%lld\n", (long long)getS(&neg, 1)); return 0;
    case 2: printf("%lld\n", (long long)getS(&neg, 2)); return 0;
    case 3: printf("%lld\n", (long long)getS(&neg, -2)); return 0;
  }
  return 99;
}
"#;

/// Links `obj` with `c_main` (and `libsal_rt.a` when `rt` is set) into `dir/name`.
fn link(dir: &Path, name: &str, obj_bytes: &[u8], c_main: &str, rt: bool) -> PathBuf {
    let (obj, exe) = (dir.join(format!("{name}.o")), dir.join(name));
    fs::write(&obj, obj_bytes).expect("write object");
    if rt {
        let archive = dir.join(format!("lib{name}_rt.a"));
        let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, c_main, &exe)
    } else {
        link_c_harness_with_libs(&obj, &[], &[], c_main, &exe)
    }
    .unwrap_or_else(|e| panic!("{name}: link: {e}"));
    exe
}

fn run(exe: &Path, arg: &str) -> Output {
    Command::new(exe).arg(arg).output().expect("run harness")
}

/// LLVM `-O3` / `-Oz` objects of `src` (named `O3` / `Oz`), each with its runtime need.
fn llvm_objects(src: &str) -> Vec<(String, Vec<u8>, bool)> {
    let module = check_sal(src);
    [LlvmOptLevel::O3, LlvmOptLevel::Oz]
        .into_iter()
        .map(|opt| {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() })
                .unwrap_or_else(|e| panic!("{opt:?}: {e}"));
            let rt = art.needs_sal_runtime();
            (format!("{opt:?}"), art.object_bytes, rt)
        })
        .collect()
}

#[test]
fn bool_bytes_from_c_memory_are_canonical_on_llvm_and_aot() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang");
        return;
    }
    let dir = TempDir::new("rt4_bool_ffi");
    let mut builds = llvm_objects(BOOL_SAL);
    let aot = compile_module_object(&check_sal(BOOL_SAL)).expect("Cranelift AOT object");
    builds.push(("aot".to_string(), aot.object_bytes, false));
    for (name, bytes, rt) in builds {
        let exe = link(dir.path(), &format!("bool_{name}"), &bytes, BOOL_C, rt);
        let out = run(&exe, "0");
        assert!(out.status.success(), "{name}: crashed: {:?}", out.status);
        let text = String::from_utf8_lossy(&out.stdout);
        assert_eq!(text.lines().collect::<Vec<_>>(), [ALL_TRUE; 3], "{name}: bytes 1 / 2 / 255 must all read as `true`:\n{text}");
    }
}

#[test]
fn exhaustive_bool_match_never_defaults_to_unreachable() {
    let module = check_sal(BOOL_SAL);
    for entry in ["matchB", "editMatch", "arrMatch", "fillMatch"] {
        let ir = emit_module_llvm_ir(&module, Some(&[entry])).unwrap_or_else(|e| panic!("{entry}: {e}"));
        assert!(!ir.contains("match_unreach"), "{entry}: a `Bool` switch default must go to the `true` arm:\n{ir}");
        assert!(ir.contains("icmp ne i8"), "{entry}: the loaded `Bool` byte must be canonicalized:\n{ir}");
    }
}

#[test]
fn negative_foreign_slice_len_traps_on_llvm_and_aot() {
    if find_clang().is_none() {
        eprintln!("skipping: no clang");
        return;
    }
    let dir = TempDir::new("rt4_neg_len");
    let mut builds: Vec<(String, Vec<u8>, bool)> = llvm_objects(SLICE_SAL);
    for (name, bytes, rt) in llvm_objects(&format!("{SLICE_SAL}{LIST_TAIL}")) {
        assert!(rt, "{name}: the list-enabled module must keep the runtime fallback");
        builds.push((format!("{name}_list"), bytes, rt));
    }
    let aot = compile_module_object(&check_sal(SLICE_SAL)).expect("Cranelift AOT object");
    builds.push(("aot".to_string(), aot.object_bytes, true));
    for (name, bytes, rt) in builds {
        let exe = link(dir.path(), &format!("slice_{name}"), &bytes, SLICE_C, rt);
        let ok = run(&exe, "0");
        assert!(ok.status.success(), "{name}: {:?}", ok.status);
        assert_eq!(String::from_utf8_lossy(&ok.stdout).trim(), "22", "{name}");
        for case in ["1", "2", "3"] {
            let out = run(&exe, case);
            assert!(
                out.status.code().is_none_or(|c| c >= 128),
                "{name} case {case}: a view with len = -1 must trap, got {:?} printing {}",
                out.status,
                String::from_utf8_lossy(&out.stdout)
            );
        }
    }
}

//! Exclusive array views, reborrows and the foreign three-word slice ABI.

mod backend_parity;

use backend_parity::{checked, run_backends, temp_dir};
use sal_codegen::aot::link_c_harness_with_libs;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object};
use sal_core::{check_module, parse_module};
use std::process::Command;

const SAL: &str = "
record Pair
  x: Int
  y: Int
end
function bump(edit s: Slice<UInt64>) returns Unit
  for i in 0..sliceLength(s)
    sliceSet(edit s, i, sliceGet(s, i) + 1)
  end
end
function window(edit s: Slice<UInt64>) returns Unit
  bump(subSliceEdit(edit s, 1, 3))
end
function bytes(edit s: Slice<UInt8>) returns Unit
  sliceSet(edit s, 1, 249)
end
function flip(edit s: Slice<Bool>) returns Unit
  sliceSet(edit s, 0, not sliceGet(s, 0))
end
function swapPair(edit s: Slice<Pair>) returns Unit
  let p = sliceGet(s, 0)
  sliceSet(edit s, 0, Pair(x: p.y, y: p.x))
end
function parity(k: Int) returns Int
  var a: Array<UInt64, 4> = [1, 2, 3, 4]
  var b: Array<UInt8, 2> = [8, 9]
  var flags = [false, false]
  var ps = [Pair(x: k, y: 7)]
  window(asEditSlice(edit a))
  bytes(asEditSlice(edit b))
  flip(asEditSlice(edit flags))
  swapPair(asEditSlice(edit ps))
  if arrayGet(flags, 0) and not arrayGet(flags, 1)
    let n = arrayGet(a, 0) * 1000 + arrayGet(a, 1) * 100 + arrayGet(a, 2) * 10 + arrayGet(a, 3)
    let p = arrayGet(ps, 0)
    return (n as Int) + (arrayGet(b, 1) as Int) + p.x * 10000 + p.y
  end
  return -1
end
";

#[test]
fn edit_slice_parity() {
    let cases = [("parity", vec![6], 71_599), ("parity", vec![-10], 71_583)];
    run_backends("edit_slice", SAL, &cases, false);
}

const FFI: &str = "
function writeAt(edit s: Slice<UInt64>, i: Int) returns Unit
  sliceSet(edit s, i, 42)
end
function pastEnd(edit s: Slice<UInt64>) returns Unit
  for i in 0..sliceLength(s)
    sliceSet(edit s, i + 1, 42)
  end
end
";

const C: &str = r"
#include <stdint.h>
#include <stdlib.h>
#include <signal.h>
struct view { uint64_t *base; int64_t len, list; };
extern void bump(struct view *), writeAt(struct view *, int64_t), pastEnd(struct view *);
static void trap(int sig) { _Exit(128 + sig); }
int main(int argc, char **argv) {
  signal(SIGILL, trap); signal(SIGTRAP, trap); signal(SIGABRT, trap);
  struct view v = {calloc(501, sizeof(uint64_t)), 500, 0};
  if (!v.base || argc < 2) return 2;
  switch (atoi(argv[1])) {
    case 0:
      bump(&v);
      for (int i=0; i<500; i++) if (v.base[i]!=1) return 3;
      if (v.base[500]) return 4;
      break;
    case 1: v.len = -1; writeAt(&v, 0); break;
    case 2: writeAt(&v, -1); break;
    case 3: writeAt(&v, 500); break;
    case 4: v.list = 1; writeAt(&v, 0); break;
    case 5: pastEnd(&v); break;
    case 6: v.len = -1; bump(&v); break;
  }
  free(v.base);
  return 0;
}
";

#[test]
fn standalone_edit_slice_abi() {
    if find_clang().is_none() { return; }
    let dir = temp_dir("edit_slice_abi");
    let module = checked(&format!("{SAL}{FFI}"));
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions {
            opt, entries: Some(vec!["bump".into(), "writeAt".into(), "pastEnd".into()]),
            ..LlvmBuildOptions::default()
        };
        let art = compile_module_llvm_object(&module, &options).expect("LLVM");
        assert!(!art.needs_sal_runtime());
        for (name, checked) in [("bump", false), ("pastEnd", true)] {
            let signature = format!("@\".sal.body.{name}\"(");
            let body = art.ir.split("define ").find(|f| f.lines().next().is_some_and(|l| l.contains(&signature))).expect("private implementation");
            assert_eq!(body.contains("icmp uge i64"), checked, "{name}: {body}");
        }
        let obj = dir.join("edit.o");
        let exe = dir.join("edit");
        std::fs::write(&obj, art.object_bytes).expect("write object");
        let nm = Command::new("nm").arg("-u").arg(&obj).output().expect("nm");
        let text = String::from_utf8_lossy(&nm.stdout);
        eprintln!("{opt:?} nm -u: {text:?}");
        assert!(nm.status.success() && !text.contains("sal_rt_"));
        link_c_harness_with_libs(&obj, &[], &[], C, &exe).expect("standalone link");
        let run = |case: &str| Command::new(&exe).arg(case).output().expect("run").status;
        assert!(run("0").success());
        for case in ["1", "2", "3", "4", "5", "6"] {
            assert!(run(case).code().is_some_and(|c| c >= 128), "{opt:?} case {case}");
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn reject_aliases_and_invalid_origins() {
    let helpers = "function both(a: Array<Int, 2>, edit s: Slice<Int>) returns Unit\nend\n\
        function two(edit a: Slice<Int>, edit b: Slice<Int>) returns Unit\nend\n\
        function views(s: Slice<Int>, edit a: Slice<Int>) returns Unit\nend\n\
        function one(edit a: Slice<Int>) returns Unit\nend\n";
    for body in [
        "var a = [1,2]\n both(a, asEditSlice(edit a))",
        "var a = [1,2]\n views(asSlice(a), asEditSlice(edit a))",
        "var a = [1,2]\n views(asSlice(a), subSliceEdit(asEditSlice(edit a), 0, 1))",
        "var a = [1,2]\n two(asEditSlice(edit a), asEditSlice(edit a))",
        "let a = [1,2]\n one(asEditSlice(edit a))",
        "var a = [1,2]\n let s = asSlice(a)\n one(asEditSlice(edit a))",
        "var a = [1,2]\n let s = asEditSlice(edit a)",
    ] {
        let src = format!("{helpers}function f() returns Unit\n {body}\nend\n");
        assert!(check_module(&parse_module(&src).expect("syntax")).is_err(), "{body}");
    }
    for src in [
        "law bad(edit s: Slice<Int>)\n ensures true\nend\n",
        "function bad(edit s: Slice<Int>) returns Unit\n s = subSlice(s, 0, 0)\nend\n",
        "function bad(edit xs: List<Int>) returns Unit\n one(asEditSlice(edit xs))\nend\n",
        "function bad(edit s: Slice<Int>) returns Unit\n two(edit s, edit s)\nend\n",
    ] {
        assert!(check_module(&parse_module(&format!("{helpers}{src}")).expect("syntax")).is_err(), "{src}");
    }
}

#[test]
fn edit_slice_traps() {
    let module = checked("function put(i: Int) returns Int\n var a = [1,2,3]\n sliceSet(subSliceEdit(asEditSlice(edit a), 1, 2), i, 9)\n return arrayGet(a, 1)\nend\n");
    let jit = sal_codegen::compile_module_native(&module).expect("JIT");
    assert_eq!(jit.call_i64("put", &[0]).ok(), Some(9));
    for index in [-1, 1] {
        assert!(jit.call_i64("put", &[index]).is_err());
    }
    if Command::new("node").arg("--version").output().is_ok() {
        let wasm = sal_codegen::compile_module_wasm(&module).expect("WASM");
        let put = |i| sal_codegen::wasm::run_wasm_with_runtime(&wasm.bytes, "put", &[i]);
        assert_eq!(put(0).ok(), Some(9));
        assert!(put(-1).is_err());
        assert!(put(1).is_err());
    }
}

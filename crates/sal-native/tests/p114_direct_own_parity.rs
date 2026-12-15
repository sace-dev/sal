//! SAL 1.1.4 Track B3: the direct-ownership pass in every native pipeline. Exclusive fresh
//! `List` / `Map` / `Set` / `Queue` locals reach the `*_unique` / `*_drop_direct` runtime entry
//! points in LLVM IR and in the Cranelift AOT object; aliased (`let ys = xs`), cloned,
//! branch-joined, loop-cloned and slice-borrowed handles keep the copy-on-write symbols. Every
//! case returns the same value on the Cranelift JIT, the Cranelift AOT object and LLVM `-O3` /
//! `-Oz`, and leaves `sal_rt_live_allocations() == 0` when read in the caller's frame.

mod common;

use common::{TempDir, check_sal, compile_and_link_aot, lock_and_reset};
use sal_core::ast::Module;
use sal_mir::mir::lower_module_to_mir;
use sal_mir::mir::own_pass::DIRECT_RT_SYMBOLS;
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

/// Exclusive fresh locals of every container family.
const UNIQUE_SRC: &str = r"
function sumOf(s: Slice<Int>) returns Int
  return sliceLength(s)
end

function listFresh(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  for i in 0..n
    listPush(xs, i * 3)
  end
  listSet(xs, 0, 7)
  let len = listLength(xs)
  var total = 0
  for i in 0..len
    total = total + listGet(xs, i)
  end
  listDrop(xs)
  return total * 100 + len
end

function mapFresh(n: Int) returns Int effects [alloc]
  let m: Map<Int, Int> = mapNew()
  for i in 0..n
    mapSet(m, i, i * i)
  end
  mapRemove(m, 1)
  let r = mapLength(m) * 1000 + mapGet(m, 3)
  mapDrop(m)
  return r
end

function setFresh(n: Int) returns Int effects [alloc]
  let s: Set<Int> = setNew()
  for i in 0..n
    setInsert(s, i)
    setInsert(s, i)
  end
  setRemove(s, 0)
  let r = setLength(s)
  setDrop(s)
  return r
end

function queueFresh(n: Int) returns Int effects [alloc]
  let q: Queue<Int> = queueNew()
  for i in 0..n
    queuePush(q, i + 10)
  end
  let a = queuePop(q)
  let b = queuePop(q)
  let r = queueLength(q) * 10000 + a * 100 + b
  queueDrop(q)
  return r
end
";

/// Shared or borrowed handles: aliases, clones, branch joins, loop-carried clones and slices.
const COW_SRC: &str = r"
function aliased() returns Int effects [alloc]
  let xs: List<Int> = listNew()
  let ys = xs
  listPush(xs, 1)
  listPush(xs, 2)
  let n = listLength(ys)
  listDrop(xs)
  return n
end

function cloned() returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let ys = listClone(xs)
  listPush(xs, 2)
  listPush(ys, 3)
  listPush(xs, 4)
  let r = listLength(xs) * 100 + listLength(ys) * 10 + listGet(ys, 1)
  listDrop(ys)
  listDrop(xs)
  return r
end

function branched(k: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  if k > 0
    let ys = xs
    listPush(ys, 7)
  end
  listPush(xs, 1)
  listPush(xs, 2)
  let n = listLength(xs)
  listDrop(xs)
  return n
end

function loopCloned(n: Int) returns Int effects [alloc]
  let xs: List<Int> = listNew()
  var keep: List<Int> = listNew()
  for i in 0..n
    listPush(xs, i)
    listDrop(keep)
    keep = listClone(xs)
  end
  listPush(xs, 0)
  listPush(xs, 1)
  let r = listLength(keep) * 100 + listLength(xs)
  listDrop(keep)
  listDrop(xs)
  return r
end

function sliced() returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  var total = 0
  if total == 0
    let s = asSlice(xs)
    total = sumOf(s)
  else
    total = 1
  end
  listPush(xs, 2)
  listPush(xs, 3)
  let r = total * 10 + listLength(xs)
  listDrop(xs)
  return r
end
";

/// Red-team P0-1: no-op copy-on-write ops (duplicate insert, absent remove, out-of-bounds set)
/// leave `rc == 2`, and `edit` / `take` parameters may alias the caller's clone. Promoting such a
/// handle to `Exclusive` made the next `*_unique` / `*_drop_direct` call trap with `0`: `11`
/// instead of `21` (the trap was unchecked on AOT / LLVM), or a leaked buffer.
const NOOP_SRC: &str = r"
function dupSet() returns Int effects [alloc]
  let s: Set<Int> = setNew()
  setInsert(s, 1)
  let t = setClone(s)
  setInsert(s, 1)
  setInsert(s, 2)
  let r = setLength(s) * 10 + setLength(t)
  setDrop(t)
  setDrop(s)
  return r
end
function absentSetRemove() returns Int effects [alloc]
  let s: Set<Int> = setNew()
  setInsert(s, 1)
  let t = setClone(s)
  setRemove(s, 5)
  setInsert(s, 2)
  let r = setLength(s) * 10 + setLength(t)
  setDrop(t)
  setDrop(s)
  return r
end
function absentMapRemove() returns Int effects [alloc]
  let m: Map<Int, Int> = mapNew()
  mapSet(m, 1, 1)
  let n = mapClone(m)
  mapRemove(m, 5)
  mapSet(m, 2, 2)
  let r = mapLength(m) * 10 + mapLength(n)
  mapDrop(n)
  mapDrop(m)
  return r
end
function oobListSet() returns Int effects [alloc]
  let xs: List<Int> = listNew()
  listPush(xs, 1)
  let ys = listClone(xs)
  listSet(xs, 9, 7)
  listPush(xs, 2)
  let r = listLength(xs) * 10 + listLength(ys)
  listDrop(ys)
  listDrop(xs)
  return r
end
function addTwo(edit s: Set<Int>) returns Int effects [alloc]
  setInsert(s, 1)
  setInsert(s, 2)
  return setLength(s)
end
function editParamAttack() returns Int effects [alloc]
  let mut s: Set<Int> = setNew()
  setInsert(s, 1)
  let t = setClone(s)
  let n = addTwo(edit s)
  let r = n * 10 + setLength(t)
  setDrop(t)
  setDrop(s)
  return r
end
function dupSetLeakOrder() returns Int effects [alloc]
  let s: Set<Int> = setNew()
  setInsert(s, 1)
  let t = setClone(s)
  setInsert(s, 1)
  let r = setLength(s) * 10 + setLength(t) + 10
  setDrop(s)
  setDrop(t)
  return r
end
function consumeSet(take s: Set<Int>) returns Int effects [alloc]
  setInsert(s, 1)
  let n = setLength(s)
  setDrop(s)
  return n
end
function callTakeSetLeak() returns Int effects [alloc]
  let s: Set<Int> = setNew()
  setInsert(s, 1)
  let t = setClone(s)
  let r = consumeSet(take s) * 20 + setLength(t)
  setDrop(t)
  return r
end
";

/// `(function, arguments, expected result)`; every case must also end with zero live allocations.
type Case = (&'static str, &'static [i64], i64);

const CASES: &[Case] = &[
    ("listFresh", &[5], 3705),
    ("listFresh", &[1], 701),
    ("mapFresh", &[5], 4009),
    ("setFresh", &[6], 5),
    ("queueFresh", &[4], 21_011),
    ("aliased", &[], 2),
    ("cloned", &[], 323),
    ("branched", &[1], 3),
    ("branched", &[0], 2),
    ("loopCloned", &[3], 305),
    ("loopCloned", &[0], 2),
    ("sliced", &[], 13),
    ("dupSet", &[], 21),
    ("absentSetRemove", &[], 21),
    ("absentMapRemove", &[], 21),
    ("oobListSet", &[], 21),
    ("editParamAttack", &[], 21),
    ("dupSetLeakOrder", &[], 21),
    ("callTakeSetLeak", &[], 21),
];

/// Exclusive fresh locals: every listed direct symbol is called, and no copy-on-write twin is.
const UNIQUE_FNS: &[(&str, &[&str])] = &[
    ("listFresh", &["sal_rt_list_push_unique", "sal_rt_list_set_unique", "sal_rt_list_drop_direct"]),
    ("mapFresh", &["sal_rt_map_set_unique", "sal_rt_map_remove_unique", "sal_rt_map_drop_direct"]),
    ("setFresh", &["sal_rt_set_insert_unique", "sal_rt_set_remove_unique", "sal_rt_set_drop_direct"]),
    ("queueFresh", &["sal_rt_queue_push_unique", "sal_rt_queue_pop_unique", "sal_rt_queue_drop_direct"]),
];

/// Shared / borrowed handles: the copy-on-write symbols each function must keep.
const COW_FNS: &[(&str, &[&str])] = &[
    ("aliased", &["sal_rt_list_push", "sal_rt_list_drop"]),
    ("cloned", &["sal_rt_list_push"]),
    ("branched", &["sal_rt_list_push", "sal_rt_list_drop"]),
    ("loopCloned", &["sal_rt_list_push", "sal_rt_list_drop"]),
    ("sliced", &["sal_rt_list_push", "sal_rt_list_drop"]),
    ("dupSet", &["sal_rt_set_insert", "sal_rt_set_drop"]),
    ("absentSetRemove", &["sal_rt_set_remove", "sal_rt_set_insert", "sal_rt_set_drop"]),
    ("absentMapRemove", &["sal_rt_map_remove", "sal_rt_map_set", "sal_rt_map_drop"]),
    ("oobListSet", &["sal_rt_list_set", "sal_rt_list_push", "sal_rt_list_drop"]),
    ("dupSetLeakOrder", &["sal_rt_set_drop"]),
    // Exported callees keep their code in the internal `.sal.body.<name>` twin.
    (".sal.body.addTwo", &["sal_rt_set_insert"]),
    (".sal.body.consumeSet", &["sal_rt_set_insert", "sal_rt_set_drop"]),
];

/// `i64` parameter count of each direct entry point (`runtime/direct_abi.rs`).
fn arity(direct: &str) -> usize {
    match direct {
        "sal_rt_list_set_unique" | "sal_rt_map_set_unique" => 3,
        d if d.ends_with("_drop_direct") || d == "sal_rt_queue_pop_unique" => 1,
        _ => 2,
    }
}

fn call_of(symbol: &str) -> String {
    format!("@\"{symbol}\"(")
}

/// The body of `define ... @"<name>"(` in `ir`.
fn ir_function<'a>(ir: &'a str, name: &str) -> &'a str {
    let symbol = call_of(name);
    let head = ir.lines().find(|l| l.starts_with("define") && l.contains(&symbol)).unwrap_or_else(|| panic!("no `{name}` in\n{ir}"));
    let start = ir.find(head).unwrap_or(0);
    let end = ir[start..].find("\n}").map_or(ir.len(), |e| start + e);
    &ir[start..end]
}

fn module() -> Module {
    check_sal(&format!("{UNIQUE_SRC}{COW_SRC}{NOOP_SRC}"))
}

#[test]
fn source_emitters_never_see_direct_symbols() {
    let mir = lower_module_to_mir(&module(), None).expect("lower");
    let dbg = format!("{mir:?}");
    for (cow, direct) in DIRECT_RT_SYMBOLS {
        assert!(!dbg.contains(&format!("\"{direct}\"")), "`{direct}` leaked into the shared SAL-MIR");
        assert!(dbg.contains(&format!("\"{cow}\"")), "`{cow}` missing from the shared SAL-MIR");
    }
}

#[test]
fn llvm_ir_lowers_exclusive_locals_direct_and_keeps_cow_on_shared_handles() {
    let module = module();
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() };
        let (ir, _) = emit_module_llvm_ir_with(&module, &options).unwrap_or_else(|e| panic!("{opt:?}: {e}"));
        for (_, direct) in DIRECT_RT_SYMBOLS {
            let params = vec!["i64"; arity(direct)].join(", ");
            let decl = format!("declare i64 @\"{direct}\"({params}) nounwind");
            assert!(ir.lines().any(|l| l == decl), "{opt:?}: missing `{decl}`");
        }
        for (name, directs) in UNIQUE_FNS {
            let body = ir_function(&ir, name);
            for direct in *directs {
                assert!(body.contains(&call_of(direct)), "{opt:?} `{name}` must call `{direct}`:\n{body}");
            }
            for (cow, _) in DIRECT_RT_SYMBOLS {
                assert!(!body.contains(&call_of(cow)), "{opt:?} `{name}` must not call `{cow}`:\n{body}");
            }
        }
        for (name, cows) in COW_FNS {
            let body = ir_function(&ir, name);
            for cow in *cows {
                assert!(body.contains(&call_of(cow)), "{opt:?} `{name}` must keep `{cow}`:\n{body}");
            }
        }
        let cloned = ir_function(&ir, "cloned");
        assert!(cloned.contains(&call_of("sal_rt_list_push_unique")), "the clone source is unique again after its CoW write");
    }
}

#[test]
fn cranelift_aot_object_references_every_direct_symbol() {
    let art = compile_module_object(&module()).expect("AOT object");
    // Symbol-table names are NUL-terminated, so `sal_rt_list_push\0` never matches a twin.
    let has = |name: &str| {
        let needle = format!("{name}\0");
        art.object_bytes.windows(needle.len()).any(|w| w == needle.as_bytes())
    };
    assert!(art.needs_sal_runtime());
    for (_, direct) in DIRECT_RT_SYMBOLS {
        assert!(has(direct), "AOT object lacks `{direct}`");
    }
    for cow in ["sal_rt_list_push", "sal_rt_list_drop"] {
        assert!(has(cow), "AOT object lacks `{cow}` (shared handles keep CoW)");
    }
    for cow in ["sal_rt_queue_push", "sal_rt_queue_drop"] {
        assert!(!has(cow), "AOT object references `{cow}`, but only exclusive locals use it");
    }
}

#[test]
fn jit_runs_every_case_and_frees_every_buffer() {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&module()).expect("JIT");
    for (name, args, want) in CASES {
        let got = compiled.call_i64(name, args).unwrap_or_else(|e| panic!("JIT {name}{args:?}: {e}"));
        assert_eq!(got, *want, "JIT {name}{args:?}");
        assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}{args:?} leaked");
    }
}

/// C driver: `argv[1]` picks a case; prints its result and the live allocation count after it.
fn harness() -> String {
    let mut out = String::from("#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\nextern int64_t sal_rt_live_allocations(void);\n");
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in CASES.iter().enumerate() {
        decls.insert(*name, if args.is_empty() { "void".to_string() } else { vec!["int64_t"; args.len()].join(", ") });
        let call: Vec<String> = args.iter().map(|a| format!("{a}LL")).collect();
        let _ = writeln!(body, "    case {idx}: r = {name}({}); break;", call.join(", "));
    }
    for (name, params) in decls {
        let _ = writeln!(out, "extern int64_t {name}({params});");
    }
    let _ = write!(
        out,
        "int main(int argc, char **argv) {{\n  int64_t r = 0;\n  switch (argc > 1 ? atoi(argv[1]) : -1) {{\n{body}    default: return 99;\n  }}\n\
         \x20 printf(\"%lld %lld\\n\", (long long)r, (long long)sal_rt_live_allocations());\n  return 0;\n}}\n"
    );
    out
}

/// Run every case of `exe` and pin `(result, live allocations)` to `(expected, 0)`.
fn check_exe(label: &str, exe: &Path) {
    for (idx, (name, args, want)) in CASES.iter().enumerate() {
        let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
        let text = String::from_utf8_lossy(&out.stdout);
        assert!(out.status.success(), "{label} {name}{args:?} failed ({:?}): {text}", out.status);
        assert_eq!(text.trim(), format!("{want} 0"), "{label} {name}{args:?}");
    }
}

#[test]
fn aot_and_llvm_o3_oz_match_the_jit_with_zero_leaks() {
    let module = module();
    if find_clang().is_none() {
        eprintln!("skipping native execution: no clang found");
        return;
    }
    let dir = TempDir::new("p114_direct_own");
    let archive = dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    let c_main = harness();
    let (_aot_dir, aot_exe) = compile_and_link_aot(&module, &c_main, "p114_direct_own_aot", Some((archive.as_path(), flags.as_slice())));
    check_exe("AOT", &aot_exe);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let options = LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &options).unwrap_or_else(|e| panic!("LLVM {opt:?}: {e}"));
        assert!(art.ir.contains(&call_of("sal_rt_list_push_unique")), "LLVM {opt:?} artifact IR is direct");
        let (obj, exe) = (dir.path().join(format!("{opt:?}.o")), dir.path().join(format!("{opt:?}")));
        fs::write(&obj, &art.object_bytes).expect("write object");
        link_c_harness_with_libs(&obj, &[archive.as_path()], &flags, &c_main, &exe).unwrap_or_else(|e| panic!("link {opt:?}: {e}\n{}", art.ir));
        check_exe(&format!("LLVM {opt:?}"), &exe);
    }
}

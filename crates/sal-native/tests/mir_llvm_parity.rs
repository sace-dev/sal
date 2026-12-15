//! `SAL-MIR` + LLVM IR release (`clang -O3`) and size (`clang -Oz`) backend parity against the
//! Cranelift JIT and Cranelift AOT backends: every case runs on all four and must agree exactly
//! (same value, or a trap), and selected cases are also pinned to an absolute expected result.

use sal_core::numeric::IntWidth;
use sal_mir::MirError;
use sal_native::{
    JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object,
    compile_module_native, compile_module_object, emit_module_llvm_ir,
};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

mod common;

use common::{TempDir, check_sal, lock_and_reset};
use sal_native::aot::{build_runtime_staticlib, link_c_harness_with_libs};
use sal_native::llvm::{emit_mir_llvm_ir, find_clang};
use sal_mir::mir::{
    MirArg, MirChoice, MirDecFrame, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule,
    MirParam, MirPlace, MirRecord, MirStmt, MirType, TRAP_CONTRACT, lower_module_to_mir,
    optimize_mir, verify_mir,
};
use sal_core::ast::ParamMode;

#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Value(i64),
    Trap,
}

#[derive(Debug, Clone, Copy)]
enum Exp {
    V(i64),
    Trap,
    Any,
}

type Case = (&'static str, &'static [i64], Exp);

fn c_lit(v: i64) -> String {
    if v == i64::MIN { "(-9223372036854775807LL - 1)".to_string() } else { format!("{v}LL") }
}

fn harness(cases: &[Case]) -> String {
    let mut decls = std::collections::BTreeMap::new();
    let mut body = String::new();
    for (idx, (name, args, _)) in cases.iter().enumerate() {
        decls.insert(*name, vec!["int64_t"; args.len()].join(", "));
        let call: Vec<String> = args.iter().map(|a| c_lit(*a)).collect();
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

fn llvm_object(module: &sal_core::ast::Module, opt: LlvmOptLevel) -> Vec<u8> {
    let options = LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() };
    compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("LLVM {opt:?} build failed: {e}")).object_bytes
}

fn native_outcome(exe: &Path, idx: usize) -> Outcome {
    let out = Command::new(exe).arg(idx.to_string()).output().expect("run native case");
    if out.status.success() {
        let text = String::from_utf8_lossy(&out.stdout);
        return Outcome::Value(text.trim().parse().unwrap_or_else(|_| panic!("bad output `{text}`")));
    }
    match out.status.code() {
        Some(c) if c >= 128 => Outcome::Trap,
        other => panic!("{} case {idx} crashed ({other:?}): {}", exe.display(), String::from_utf8_lossy(&out.stderr)),
    }
}

/// Build Cranelift AOT, LLVM `-O3`, and LLVM `-Oz` executables and compare every case with the JIT.
fn assert_parity(label: &str, src: &str, cases: &[Case], rt: Option<(&Path, &[String])>) {
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM parity: no clang found");
        return;
    }
    let module = check_sal(src);
    let dir = TempDir::new(label);
    let c_main = harness(cases);
    let libs: Vec<&Path> = rt.iter().map(|(p, _)| *p).collect();
    let flags: Vec<String> = rt.map(|(_, f)| f.to_vec()).unwrap_or_default();
    let objects = [
        ("cranelift_aot", compile_module_object(&module).expect("Cranelift AOT").object_bytes),
        ("llvm_o3", llvm_object(&module, LlvmOptLevel::O3)),
        ("llvm_oz", llvm_object(&module, LlvmOptLevel::Oz)),
    ];
    let mut exes = Vec::new();
    for (tag, bytes) in objects {
        let obj = dir.path().join(format!("{tag}.o"));
        let exe = dir.path().join(tag);
        fs::write(&obj, bytes).expect("write object");
        link_c_harness_with_libs(&obj, &libs, &flags, &c_main, &exe)
            .unwrap_or_else(|e| panic!("link {label}/{tag}: {e}"));
        exes.push((tag, exe));
    }
    let jit = compile_module_native(&module).expect("Cranelift JIT");
    for (idx, (name, args, exp)) in cases.iter().enumerate() {
        let jit_out = {
            let _guard = lock_and_reset();
            match jit.call_i64(name, args) {
                Ok(v) => Outcome::Value(v),
                Err(JitError::RuntimeTrap { .. }) => Outcome::Trap,
                Err(e) => panic!("{label}: JIT {name}{args:?}: {e}"),
            }
        };
        match exp {
            Exp::V(v) => assert_eq!(jit_out, Outcome::Value(*v), "{label}: JIT {name}{args:?}"),
            Exp::Trap => assert_eq!(jit_out, Outcome::Trap, "{label}: JIT {name}{args:?}"),
            Exp::Any => {}
        }
        for (tag, exe) in &exes {
            assert_eq!(native_outcome(exe, idx), jit_out, "{label}: {tag} {name}{args:?} diverged from JIT");
        }
    }
}

const INT_SAL: &str = "\
function addI8(a: Int, b: Int) returns Int do return ((a as Int8) + (b as Int8)) as Int end\n\
function subU8(a: Int, b: Int) returns Int do return ((a as UInt8) - (b as UInt8)) as Int end\n\
function mulI16(a: Int, b: Int) returns Int do return ((a as Int16) * (b as Int16)) as Int end\n\
function mulU16(a: Int, b: Int) returns Int do return ((a as UInt16) * (b as UInt16)) as Int end\n\
function addI32(a: Int, b: Int) returns Int do return ((a as Int32) + (b as Int32)) as Int end\n\
function mulU32(a: Int, b: Int) returns Int do return ((a as UInt32) * (b as UInt32)) as Int end\n\
function addI64(a: Int, b: Int) returns Int do return a + b end\n\
function mulI64(a: Int, b: Int) returns Int do return a * b end\n\
function subU64(a: Int, b: Int) returns Int do return ((a as UInt64) - (b as UInt64)) as Int end\n\
function divI32(a: Int, b: Int) returns Int do return ((a as Int32) / (b as Int32)) as Int end\n\
function remI8(a: Int, b: Int) returns Int do return ((a as Int8) % (b as Int8)) as Int end\n\
function divI64(a: Int, b: Int) returns Int do return a / b end\n\
function divU16(a: Int, b: Int) returns Int do return ((a as UInt16) / (b as UInt16)) as Int end\n\
function negI8(a: Int) returns Int do return (-(a as Int8)) as Int end\n\
function narrowU8(a: Int) returns Int do return (a as UInt8) as Int end\n\
function constFold() returns Int\ndo\n  let x: Int32 = 1000 * 1000 + 7\n  return (x as Int) + (3 - 5)\nend\n\
function constTrap() returns Int\ndo\n  let x: Int8 = (100 as Int8) + (100 as Int8)\n  return x as Int\nend\n";

const INT_CASES: &[Case] = &[
    ("addI8", &[100, 27], Exp::V(127)), ("addI8", &[100, 28], Exp::Trap), ("addI8", &[-100, -28], Exp::V(-128)),
    ("subU8", &[5, 3], Exp::V(2)), ("subU8", &[3, 4], Exp::Trap),
    ("mulI16", &[181, 181], Exp::V(32761)), ("mulI16", &[200, 200], Exp::Trap),
    ("mulU16", &[255, 257], Exp::V(65535)), ("mulU16", &[256, 256], Exp::Trap),
    ("addI32", &[2_147_483_000, 647], Exp::V(2_147_483_647)), ("addI32", &[2_147_483_647, 1], Exp::Trap),
    ("mulU32", &[65536, 65535], Exp::V(4_294_901_760)), ("mulU32", &[65536, 65536], Exp::Trap),
    ("addI64", &[i64::MAX, 0], Exp::V(i64::MAX)), ("addI64", &[i64::MAX, 1], Exp::Trap),
    ("mulI64", &[-4_611_686_018_427_387_904, 2], Exp::V(i64::MIN)), ("mulI64", &[i64::MIN, -1], Exp::Trap),
    ("subU64", &[10, 3], Exp::V(7)), ("subU64", &[3, 10], Exp::Trap), ("subU64", &[-1, 0], Exp::Trap),
    ("divI32", &[-7, 2], Exp::V(-3)), ("divI32", &[-2_147_483_648, -1], Exp::Trap), ("divI32", &[1, 0], Exp::Trap),
    ("remI8", &[-7, 3], Exp::V(-1)), ("remI8", &[-128, -1], Exp::Trap), ("remI8", &[5, 0], Exp::Trap),
    ("divI64", &[-9, 4], Exp::V(-2)), ("divI64", &[i64::MIN, -1], Exp::Trap), ("divI64", &[9, 0], Exp::Trap),
    ("divU16", &[65535, 256], Exp::V(255)),
    ("negI8", &[-127], Exp::V(127)), ("negI8", &[-128], Exp::Trap),
    ("narrowU8", &[255], Exp::V(255)), ("narrowU8", &[256], Exp::Trap), ("narrowU8", &[-1], Exp::Trap),
    ("constFold", &[], Exp::V(1_000_005)), ("constTrap", &[], Exp::Trap),
];

const FLOAT_SAL: &str = "\
function fdiv(a: Int, b: Int) returns Int\ndo\n  let x = (a as Float) / (b as Float)\n  return (x * 1000.0) as Int\nend\n\
function f32mix(a: Int, b: Int) returns Int\ndo\n  let x: Float32 = (a as Float32) / (b as Float32)\n  let y: Float32 = x * 3.5\n  return (y * 1000.0) as Int\nend\n\
function nanCheck(a: Int, b: Int) returns Int\ndo\n  let x = (a as Float) / (b as Float)\n  let mut r = 0\n\
  if x != x\n    r = r + 1\n  end\n  if x == x\n    r = r + 2\n  end\n  if x < 1.0\n    r = r + 4\n  end\n  return r\nend\n\
function f2i8(a: Int, b: Int) returns Int do return (((a as Float) / (b as Float)) as Int8) as Int end\n\
function f2u64(a: Int, b: Int) returns Int do return (((a as Float) / (b as Float)) as UInt64) as Int end\n\
function f32toI16(a: Int) returns Int\ndo\n  let x: Float32 = (a as Float32) * 1.5\n  return (x as Int16) as Int\nend\n\
function demote(a: Int) returns Int\ndo\n  let x: Float = (a as Float) / 3.0\n  let y: Float32 = x as Float32\n  return ((y as Float) * 1000000.0) as Int\nend\n";

const FLOAT_CASES: &[Case] = &[
    ("fdiv", &[1, 3], Exp::V(333)), ("fdiv", &[-7, 2], Exp::V(-3500)), ("fdiv", &[1, 0], Exp::Trap), ("fdiv", &[0, 0], Exp::Trap),
    ("f32mix", &[1, 3], Exp::Any), ("f32mix", &[-22, 7], Exp::Any),
    ("nanCheck", &[0, 0], Exp::V(1)), ("nanCheck", &[1, 3], Exp::V(6)), ("nanCheck", &[5, 2], Exp::V(2)),
    ("f2i8", &[255, 2], Exp::V(127)), ("f2i8", &[256, 2], Exp::Trap), ("f2i8", &[-257, 2], Exp::V(-128)), ("f2i8", &[-259, 2], Exp::Trap),
    ("f2u64", &[-1, 2], Exp::V(0)), ("f2u64", &[-2, 1], Exp::Trap), ("f2u64", &[1, 0], Exp::Trap),
    ("f32toI16", &[21845], Exp::V(32767)), ("f32toI16", &[21846], Exp::Trap),
    ("demote", &[1], Exp::Any), ("demote", &[-2], Exp::Any),
];

const AGG_SAL: &str = "\
record Point\n  x: Int\n  y: Int\nend\n\
record Rect\n  lo: Point\n  hi: Point\n  tag: Int8\nend\n\
choice Shape\n  Dot\n  Box(r: Rect, scale: Int)\n  Line(a: Point, b: Point)\nend\n\
function bump(edit p: Point, dx: Int) returns Unit\ndo\n  p.x = p.x + dx\n  p.y = p.y * 2\nend\n\
function grow(edit r: Rect, d: Int) returns Unit\ndo\n  bump(edit r.lo, 0 - d)\n  bump(edit r.hi, d)\n  r.tag = r.tag + 1\nend\n\
function area(r: Rect) returns Int do return (r.hi.x - r.lo.x) * (r.hi.y - r.lo.y) end\n\
function mkShape(k: Int, v: Int) returns Shape\ndo\n  if k == 0\n    return Dot\n  end\n  if k == 1\n\
    return Box(r: Rect(lo: Point(x: 0, y: 0), hi: Point(x: v, y: v), tag: 1), scale: 3)\n  end\n\
  return Line(a: Point(x: v, y: 1), b: Point(x: 2, y: v))\nend\n\
function measure(s: Shape) returns Int\ndo\n  match s\n    case Dot\n      return -1\n    case Box(r, scale)\n\
      return area(r) * scale + (r.tag as Int)\n    case Line(a, b)\n      return a.x * b.y - a.y * b.x\n  end\n  return 0\nend\n\
function aggTest(k: Int, v: Int) returns Int\ndo\n\
  let mut r = Rect(lo: Point(x: 1, y: 2), hi: Point(x: v, y: v + 3), tag: 7)\n  let saved = r\n  grow(edit r, 2)\n\
  let mut s = mkShape(k, v)\n  let m = measure(s)\n  s = mkShape(2, m)\n\
  return area(r) * 1000 + area(saved) + measure(s) * 100000 + (r.tag as Int) + m * 10\nend\n\
function tagOverflow(v: Int) returns Int\ndo\n\
  let mut r = Rect(lo: Point(x: 0, y: 0), hi: Point(x: 1, y: 1), tag: 126)\n  grow(edit r, v)\n  grow(edit r, v)\n  return r.tag as Int\nend\n";

const AGG_CASES: &[Case] = &[
    ("aggTest", &[0, 5], Exp::Any), ("aggTest", &[1, 4], Exp::Any), ("aggTest", &[2, 9], Exp::Any),
    ("aggTest", &[1, 3_037_000_499], Exp::Trap), ("tagOverflow", &[1], Exp::Trap),
];

const CONTRACT_SAL: &str = "\
record Pair\n  a: Int\n  b: Int\nend\n\
function bounded(x: Int) returns Int\n  effects none\n  requires x >= 0\n  ensures result > x\ndo\n\
  if x > 100\n    return x\n  end\n  return x + 1\nend\n\
function bumpEdit(edit acc: Int, d: Int, bug: Int) returns Int\n  effects none\n  ensures acc == old(acc) + d\ndo\n\
  acc = acc + d + bug\n  return acc\nend\n\
function runBump(init: Int, d: Int, bug: Int) returns Int\n  effects none\ndo\n  let mut a = init\n  return bumpEdit(edit a, d, bug) * 10 + a\nend\n\
function mkPair(x: Int, bug: Int) returns Pair\n  effects none\n  ensures result.a == x\ndo\n  return Pair(a: x + bug, b: x)\nend\n\
function usePair(x: Int, bug: Int) returns Int\n  effects none\ndo\n  let p = mkPair(x, bug)\n  return p.a + p.b\nend\n\
function setTo(edit v: Int, n: Int) returns Unit\n  effects none\n  ensures v == n\ndo\n  v = n\nend\n\
function runSet(n: Int) returns Int\n  effects none\ndo\n  let mut v = 0\n  setTo(edit v, n)\n  return v\nend\n";

const CONTRACT_CASES: &[Case] = &[
    ("bounded", &[5], Exp::V(6)), ("bounded", &[-1], Exp::Trap), ("bounded", &[101], Exp::Trap),
    ("runBump", &[1, 2, 0], Exp::V(33)), ("runBump", &[1, 2, 1], Exp::Trap),
    ("usePair", &[4, 0], Exp::V(8)), ("usePair", &[4, 1], Exp::Trap), ("runSet", &[42], Exp::V(42)),
];

const RT_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function decSum(n: Int) returns Int\ndo\n  let mut acc: Decimal = 0.0\n  let mut i = 0\n\
  while i < n\n    acc = acc + 0.1\n    i = i + 1\n  end\n  return (acc * 10.0) as Int\nend\n\
function decLeak(n: Int) returns Int\ndo\n  let x = decSum(n)\n  return sal_rt_live_allocations() * 1000 + x\nend\n\
function decOverflow() returns Int\ndo\n  let a: Decimal = 1000000000000000000\n  let b: Decimal = a * a\n  return b as Int\nend\n\
function decToU8(a: Int) returns Int\ndo\n  let d: Decimal = (a as Decimal) * 1.5\n  return (d as UInt8) as Int\nend\n\
function strTest() returns Int\n  effects [alloc]\ndo\n  let s = \"h\u{e9}llo world\"\n  let t = stringSlice(s, 1, 4)\n\
  let mut eq = 0\n  if stringEquals(t, stringSlice(s, 1, 4))\n    eq = 1\n  end\n\
  return stringLength(s) * 100 + stringByteAt(t, 2) + eq\nend\n\
function strOob(i: Int) returns Int\n  effects [alloc]\ndo\n  return stringByteAt(\"abc\", i)\nend\n\
function bytesTest(i: Int) returns Int\n  effects [alloc]\ndo\n  let b: Bytes = bytesNew()\n  let x = bytesPush(b, 7)\n  let y = bytesPush(b, 250)\n\
  return (bytesGet(b, i) as Int) + bytesLength(b) * 1000 + x + y\nend\n\
function collTest(i: Int) returns Int\n  effects [alloc]\ndo\n  let xs = listNew()\n  let _ = listPush(xs, 10)\n  let _ = listPush(xs, 20)\n\
  let m = mapNew()\n  let _ = mapSet(m, 5, 50)\n  let p = poolNewBounded(4)\n  let id = poolAlloc(p, 99)\n\
  let mut total = listGet(xs, i) + listLength(xs) * 100 + mapGet(m, 5) * 1000 + poolGet(p, id) * 100000\n\
  if mapHas(m, 6)\n    total = total + 1\n  end\n  let _ = listDrop(xs)\n  let _ = mapDrop(m)\n  return total\nend\n";

const RT_CASES: &[Case] = &[
    ("decSum", &[7], Exp::V(7)), ("decLeak", &[5], Exp::V(5)), ("decOverflow", &[], Exp::Trap),
    ("decToU8", &[100], Exp::V(150)), ("decToU8", &[200], Exp::Trap),
    ("strTest", &[], Exp::Any), ("strOob", &[2], Exp::V(99)), ("strOob", &[3], Exp::Trap),
    ("bytesTest", &[1], Exp::Any), ("bytesTest", &[5], Exp::Trap), ("collTest", &[1], Exp::Any), ("collTest", &[5], Exp::Trap),
];

#[test]
fn llvm_checked_integer_parity_all_widths() {
    assert_parity("llvm_int", INT_SAL, INT_CASES, None);
}

#[test]
fn llvm_float_math_and_cast_trap_parity() {
    assert_parity("llvm_float", FLOAT_SAL, FLOAT_CASES, None);
}

#[test]
fn llvm_records_edit_noalias_and_choice_match_parity() {
    assert_parity("llvm_agg", AGG_SAL, AGG_CASES, None);
}

#[test]
fn llvm_requires_ensures_old_contract_parity() {
    assert_parity("llvm_contract", CONTRACT_SAL, CONTRACT_CASES, None);
}

#[test]
fn llvm_decimal_and_alloc_runtime_parity_with_libsal_rt() {
    if find_clang().is_none() {
        return;
    }
    let rt_dir = TempDir::new("llvm_rt_lib");
    let archive = rt_dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    assert_parity("llvm_rt", RT_SAL, RT_CASES, Some((&archive, &flags)));
}

#[test]
fn mir_constant_folding_never_folds_overflow() {
    let mir = lower_module_to_mir(&check_sal(INT_SAL), None).expect("lower INT_SAL");
    let first_let = |name: &str| match mir.function(name).and_then(|f| f.body.first()) {
        Some(MirStmt::Let { value, .. }) => value.kind.clone(),
        other => panic!("expected leading let in `{name}`, got {other:?}"),
    };
    assert_eq!(first_let("constFold"), MirExprKind::Int(1_000_007));
    assert!(matches!(first_let("constTrap"), MirExprKind::Binary { .. }), "overflowing constant must not fold");
}

#[test]
fn llvm_ir_mvs_attributes_intrinsics_and_size_attrs() {
    let agg = lower_module_to_mir(&check_sal(AGG_SAL), None).expect("lower AGG_SAL");
    let ir = emit_mir_llvm_ir(&agg, LlvmOptLevel::O3).expect("emit AGG_SAL");
    assert!(ir.contains("define i64 @\"bump\"(ptr noalias nocapture nonnull dereferenceable(16) %p0, i64 %p1)"), "{ir}");
    assert!(ir.contains("define i64 @\"area\"(ptr noalias readonly nocapture nonnull dereferenceable(40) %p0)"), "{ir}");
    assert!(ir.contains("define internal void @.sal.trap(i32 %code) cold noreturn nounwind"), "{ir}");
    assert!(!ir.contains("minsize"), "-O3 IR must not request minsize");
    let int_ir = emit_module_llvm_ir(&check_sal(INT_SAL), None).expect("emit INT_SAL");
    for intrinsic in ["llvm.sadd.with.overflow.i8", "llvm.usub.with.overflow.i8", "llvm.umul.with.overflow.i32"] {
        assert!(int_ir.contains(intrinsic), "missing {intrinsic}");
    }
    let oz = emit_mir_llvm_ir(&agg, LlvmOptLevel::Oz).expect("emit Oz");
    assert!(oz.contains("attributes #0 = { nounwind optsize minsize }"), "{oz}");
}

#[test]
fn entry_tree_shaking_drops_dead_functions_externs_and_types() {
    let module = check_sal(
        "extern function missingHost(x: Int) returns Int effects [ffi]\nrecord Unused\n  v: Int\nend\n\
         record Used\n  v: Int\nend\n\
         function deadHelper(x: Int) returns Int effects [ffi] do return missingHost(x) end\n\
         function helper(x: Int) returns Int\ndo\n  let u = Used(v: x)\n  return u.v * 2\nend\n\
         function liveMain(x: Int) returns Int do return helper(x) + 1 end\n",
    );
    let mir = lower_module_to_mir(&module, Some(&["liveMain"])).expect("tree-shake");
    let names: Vec<&str> = mir.functions.iter().map(|f| f.name.as_str()).collect();
    assert_eq!(names, ["helper", "liveMain"]);
    assert!(mir.externs.is_empty());
    assert!(mir.records.contains_key("Used") && !mir.records.contains_key("Unused"));
    let shaken = emit_module_llvm_ir(&module, Some(&["liveMain"])).expect("emit shaken");
    assert!(shaken.contains("@\"liveMain\"") && !shaken.contains("deadHelper") && !shaken.contains("missingHost"));
    let full = emit_module_llvm_ir(&module, None).expect("emit full");
    assert!(full.contains("@\"deadHelper\"") && full.contains("declare i64 @\"missingHost\"(i64)"));
    assert!(matches!(lower_module_to_mir(&module, Some(&["nope"])), Err(MirError::EntryNotFound(_))));
    if find_clang().is_some() {
        let opts = LlvmBuildOptions { opt: LlvmOptLevel::Oz, entries: Some(vec!["liveMain".to_string()]), ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(&module, &opts).expect("Oz tree-shaken object");
        assert_eq!(art.exports, ["liveMain"], "`internal` helpers are not exported");
        assert!(!art.needs_sal_runtime() && !art.object_bytes.is_empty());
    }
}

#[test]
fn verify_mir_accepts_valid_lowered_and_optimized_modules() {
    for src in [INT_SAL, FLOAT_SAL, AGG_SAL, CONTRACT_SAL, RT_SAL] {
        let mut mir = lower_module_to_mir(&check_sal(src), None).expect("lower valid SAL");
        verify_mir(&mir).expect("lowered MIR must verify");
        optimize_mir(&mut mir).expect("optimized MIR must verify");
    }
    let exhaustive = check_sal(
        "choice Flag\n  On\n  Off\nend\n\
         function flagToInt(f: Flag) returns Int\ndo\n  match f\n    case On\n      return 1\n\
         case Off\n      return 0\n  end\nend\n",
    );
    let mir = lower_module_to_mir(&exhaustive, None).expect("exhaustive choice match verifies");
    verify_mir(&mir).expect("exhaustive match passes verify_mir");
    let trap_only = MirModule {
        functions: vec![MirFunction {
            name: "alwaysTrap".to_string(),
            params: vec![],
            ret: MirType::Int(IntWidth::Int64),
            pure: true,
            body: vec![MirStmt::TrapIf { cond: MirExpr::new(MirType::Bool, MirExprKind::Bool(true)), code: TRAP_CONTRACT }],
            dec_frame: MirDecFrame::Skip,
            keep_decimals: vec![], origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export,
        }],
        ..MirModule::default()
    };
    verify_mir(&trap_only).expect("unconditional TrapIf satisfies non-Unit termination");
}

#[test]
fn verify_mir_rejects_malformed_modules_with_clear_diagnostics() {
    let i64_ty = MirType::Int(IntWidth::Int64);
    let i64_lit = |v| MirExpr::new(i64_ty.clone(), MirExprKind::Int(v));
    let bool_lit = |b| MirExpr::new(MirType::Bool, MirExprKind::Bool(b));
    let mk_fn = |name: &str, params: Vec<MirParam>, ret: MirType, body: Vec<MirStmt>| MirFunction {
        name: name.to_string(), params, ret, pure: true, body, dec_frame: MirDecFrame::Skip, keep_decimals: vec![], origin: sal_mir::mir::MirFnOrigin::User, linkage: sal_mir::mir::MirLinkage::Export,
    };
    let assert_bad = |mir: &MirModule, needle: &str| match verify_mir(mir) {
        Err(MirError::Verify { message, .. }) => assert!(message.contains(needle), "expected `{needle}` in `{message}`"),
        other => panic!("expected MirError::Verify containing `{needle}`, got {other:?}"),
    };
    let one_fn = |f: MirFunction| MirModule { functions: vec![f], ..MirModule::default() };
    let ret0 = || MirStmt::Return(Some(i64_lit(0)));
    let p_x = || MirParam { name: "x".to_string(), ty: i64_ty.clone(), mode: ParamMode::Read };

    assert_bad(&MirModule { functions: vec![mk_fn("f", vec![], MirType::Unit, vec![]), mk_fn("f", vec![], MirType::Unit, vec![])], ..MirModule::default() }, "duplicate function");
    assert_bad(&MirModule {
        functions: vec![mk_fn("f", vec![], MirType::Unit, vec![])],
        externs: vec![MirExtern { name: "f".to_string(), params: vec![], ret: MirType::Unit }],
        ..MirModule::default()
    }, "duplicate callable");
    let mut dup_agg = MirModule::default();
    dup_agg.records.insert("T".to_string(), MirRecord { name: "T".to_string(), fields: vec![], size: 8, align: 8 });
    dup_agg.choices.insert("T".to_string(), MirChoice { name: "T".to_string(), variants: vec![], size: 8, align: 8, tag_bytes: 8, origin: sal_mir::mir::MirChoiceOrigin::User });
    assert_bad(&dup_agg, "duplicate record");
    assert_bad(&one_fn(mk_fn("badRec", vec![], MirType::Record("Ghost".to_string()), vec![])), "unknown record");
    assert_bad(&one_fn(mk_fn("badCh", vec![], MirType::Choice("Phantom".to_string()), vec![])), "unknown choice");

    assert_bad(&one_fn(mk_fn("dangling", vec![], i64_ty.clone(), vec![MirStmt::Return(Some(MirExpr::new(i64_ty.clone(), MirExprKind::Local("ghost".to_string()))))])), "dangling local");
    assert_bad(&one_fn(mk_fn("danglingPlace", vec![], MirType::Unit, vec![MirStmt::Assign { place: MirPlace { local: "ghost".to_string(), fields: vec![], ty: i64_ty.clone() }, value: i64_lit(1) }])), "dangling local");
    assert_bad(&one_fn(mk_fn("outOfScope", vec![], i64_ty.clone(), vec![
        MirStmt::If { cond: bool_lit(true), then_body: vec![MirStmt::Let { name: "inner".to_string(), ty: i64_ty.clone(), value: i64_lit(1) }], else_body: vec![] },
        MirStmt::Return(Some(MirExpr::new(i64_ty.clone(), MirExprKind::Local("inner".to_string())))),
    ])), "dangling local");

    assert_bad(&one_fn(mk_fn("badTrap", vec![], MirType::Unit, vec![MirStmt::TrapIf { cond: i64_lit(1), code: TRAP_CONTRACT }])), "must be Bool");
    assert_bad(&one_fn(mk_fn("badIf", vec![], MirType::Unit, vec![MirStmt::If { cond: i64_lit(1), then_body: vec![], else_body: vec![] }])), "must be Bool");
    assert_bad(&one_fn(mk_fn("badWhile", vec![], MirType::Unit, vec![MirStmt::While { cond: i64_lit(1), body: vec![] }])), "must be Bool");

    assert_bad(&one_fn(mk_fn("badAssign", vec![p_x()], MirType::Unit, vec![MirStmt::Assign { place: MirPlace { local: "x".to_string(), fields: vec![], ty: i64_ty.clone() }, value: bool_lit(true) }])), "assign `x` expects");
    assert_bad(&one_fn(mk_fn("badLet", vec![], MirType::Unit, vec![MirStmt::Let { name: "y".to_string(), ty: i64_ty.clone(), value: bool_lit(false) }])), "let `y` expects");
    assert_bad(&one_fn(mk_fn("badRet", vec![], i64_ty.clone(), vec![MirStmt::Return(Some(bool_lit(true)))])), "return expects");

    assert_bad(&one_fn(mk_fn("noCallee", vec![], i64_ty.clone(), vec![MirStmt::Return(Some(MirExpr::new(i64_ty.clone(), MirExprKind::Call { callee: "missing".to_string(), args: vec![] })))])), "unknown function or extern");
    let callee_fn = mk_fn("callee", vec![p_x()], i64_ty.clone(), vec![ret0()]);
    assert_bad(&MirModule { functions: vec![callee_fn.clone(), mk_fn("badArity", vec![], i64_ty.clone(), vec![MirStmt::Return(Some(MirExpr::new(i64_ty.clone(), MirExprKind::Call { callee: "callee".to_string(), args: vec![] })))])], ..MirModule::default() }, "expects 1 arg");
    assert_bad(&MirModule { functions: vec![callee_fn, mk_fn("badArgTy", vec![], i64_ty.clone(), vec![MirStmt::Return(Some(MirExpr::new(i64_ty.clone(), MirExprKind::Call { callee: "callee".to_string(), args: vec![MirArg::Value(bool_lit(true))] })))])], ..MirModule::default() }, "expects Int(Int64)");

    assert_bad(&one_fn(mk_fn("emptyNonUnit", vec![], i64_ty.clone(), vec![])), "may fall through");
    assert_bad(&one_fn(mk_fn("partialIf", vec![MirParam { name: "c".to_string(), ty: MirType::Bool, mode: ParamMode::Read }], i64_ty.clone(), vec![MirStmt::If { cond: MirExpr::new(MirType::Bool, MirExprKind::Local("c".to_string())), then_body: vec![ret0()], else_body: vec![] }])), "may fall through");
    assert_bad(&one_fn(mk_fn("bareRet", vec![], i64_ty, vec![MirStmt::Return(None)])), "bare return");
}

#[test]
fn redteam_p1_3_exhaustive_choice_ensures_and_p1_4_dead_decimal_tree_shake() {
    let p13_stmt = r#"
choice Flag
  A
  B
end
record Box
  x: Int
end
function make(f: Flag) returns Box
  effects none
  ensures result.x > 0
do
  match f
    case A
      return Box(x: 7)
    case B
      return Box(x: 9)
  end
end
function entry(sel: Int) returns Int
  effects none
do
  if sel == 0
    return make(A).x
  end
  return make(B).x
end
"#;
    let m13 = common::check_sal(p13_stmt);
    let ir13 = sal_native::emit_module_llvm_ir(&m13, None).expect("lower exhaustive choice ensures");
    assert!(ir13.contains("define") && ir13.contains("make"));

    let p14_src = r#"
function deadDecimal(d: Decimal) returns Decimal
  effects none
do
  return d + 1.0
end
function liveInt(x: Int) returns Int
  effects none
do
  return x + 1
end
"#;
    let m14 = common::check_sal(p14_src);
    let ir14 = sal_native::emit_module_llvm_ir(&m14, Some(&["liveInt"])).expect("tree-shake deadDecimal");
    assert!(!ir14.contains("sal_rt_dec_mark"), "dead Decimal leaked dec_mark into liveInt:
{ir14}");
    assert!(!ir14.contains("sal_rt_dec_release_from"), "dead Decimal leaked dec_release into liveInt:
{ir14}");
}

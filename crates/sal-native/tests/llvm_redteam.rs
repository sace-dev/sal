//! Red-Team regression suite for LLVM IR + Cranelift codegen fixes:
//! - P0-1: `take` aggregate parameters (Record & Choice) never alias/clobber caller storage.
//! - P1-1: `signext` / `zeroext` C ABI attributes on narrow ints (`Int8`/`UInt8`/`Int16`/`UInt16`).
//! - P1-2: direct `extern` calls to the 6 OOB `sal_rt_*` getters trap on sticky error.
//! - P2-1: internal trap stub `@.sal.trap` never collides with a user function named `sal_trap`.
//! - P2-2: each fast loop gets its own `distinct` `!llvm.loop` metadata node.
//! - P2-3: a C caller / extern passing a non-0/1 `Bool` word (`2`, `256`) reads as `true`.

mod common;

use common::native::{NativeOutcome, ParityCase, ParityExp, assert_all_backends_parity};
use common::{TempDir, check_sal};
use sal_native::aot::build_runtime_staticlib;
use sal_native::llvm::find_clang;
use sal_native::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, emit_module_llvm_ir};
use std::fs;
use std::path::Path;
use std::process::Command;

type Case = (&'static str, &'static [i64], NativeOutcome);

// @sace-calls raw_runtime_sal
// @sace-calls assert_all_backends_parity
fn assert_all_backends(label: &str, src: &str, cases: &[Case], rt: Option<(&Path, &[String])>) {
    let module = if src.contains("extern function sal_rt_") { common::native::raw_runtime_sal(src) } else { check_sal(src) };
    let mapped: Vec<ParityCase> = cases
        .iter()
        .map(|(name, args, exp)| {
            let e = match exp {
                NativeOutcome::Value(v) => ParityExp::V(*v),
                NativeOutcome::Trap => ParityExp::Trap,
            };
            (*name, *args, e)
        })
        .collect();
    assert_all_backends_parity(label, &module, &mapped, rt.is_some());
}

const TAKE_ALIAS_SAL: &str = "\
record Inner\n  x: Int\nend\n\
choice Boxed\n  Empty\n  Val(v: Int)\nend\n\
function mutateTake(take p: Inner) returns Int\n  effects none\ndo\n  p.x = 999\n  return p.x\nend\n\
function bumpEdit(edit p: Inner) returns Int\n  effects none\ndo\n  p.x = p.x + 50\n  return p.x\nend\n\
function forwardTakeToEdit(take p: Inner) returns Int\n  effects none\ndo\n  return bumpEdit(edit p)\nend\n\
function mutateTakeChoice(take c: Boxed) returns Int\n  effects none\ndo\n  c = Val(v: 777)\n  match c\n    case Empty\n      return 0\n    case Val(v)\n      return v\n  end\nend\n\
function aliasPair(a: Inner, b: Inner) returns Int\n  effects none\ndo\n  let m = mutateTake(take a)\n  return m + b.x\nend\n\
function aliasForward(a: Inner, b: Inner) returns Int\n  effects none\ndo\n  let m = forwardTakeToEdit(take a)\n  return b.x * 1000 + m\nend\n\
function aliasChoice(a: Boxed, b: Boxed) returns Int\n  effects none\ndo\n  let changed = mutateTakeChoice(take a)\n  match b\n    case Empty\n      return -1\n    case Val(v)\n      return v * 1000 + changed\n  end\nend\n\
function reproTakeAlias() returns Int\n  effects none\ndo\n  let orig = Inner(x: 10)\n  let sum = aliasPair(orig, orig)\n  return orig.x * 10000 + sum\nend\n\
function reproTakeForwardEdit() returns Int\n  effects none\ndo\n  let orig = Inner(x: 12)\n  let res = aliasForward(orig, orig)\n  return orig.x * 100000 + res\nend\n\
function reproTakeChoice() returns Int\n  effects none\ndo\n  let orig = Val(v: 42)\n  let res = aliasChoice(orig, orig)\n  match orig\n    case Empty\n      return -1\n    case Val(v)\n      return v * 100000 + res\n  end\nend\n";

#[test]
fn p0_1_take_aggregate_params_do_not_clobber_caller_storage() {
    let ir = emit_module_llvm_ir(&check_sal(TAKE_ALIAS_SAL), None).expect("emit TAKE_ALIAS_SAL");
    assert!(
        ir.contains("define i64 @\"mutateTake\"(ptr noalias readonly nocapture nonnull dereferenceable(8) %p0)"),
        "mutateTake take param must be readonly:\n{ir}"
    );
    assert!(
        ir.split("@\".sal.body.mutateTake\"(ptr noalias").nth(1)
            .and_then(|s| s.split_once("\n}"))
            .is_some_and(|(body, _)| body.contains("load i64, ptr %p0") && body.contains("store i64 %")),
        "take aggregate param must copy into callee alloca:\n{ir}"
    );
    let cases: &[Case] = &[
        ("reproTakeAlias", &[], NativeOutcome::Value(101_009)),
        ("reproTakeForwardEdit", &[], NativeOutcome::Value(1_212_062)),
        ("reproTakeChoice", &[], NativeOutcome::Value(4_242_777)),
    ];
    assert_all_backends("p0_1_take_agg", TAKE_ALIAS_SAL, cases, None);
}

const NARROW_ABI_SAL: &str = "\
extern function c_combine_narrow(a: Int8, b: Int8, c: UInt8, d: Int16, e: UInt16) returns Int effects [ffi]\n\
extern function c_echo_i8(x: Int8) returns Int8 effects [ffi]\n\
extern function c_echo_u8(x: UInt8) returns UInt8 effects [ffi]\n\
extern function c_echo_i16(x: Int16) returns Int16 effects [ffi]\n\
extern function c_echo_u16(x: UInt16) returns UInt16 effects [ffi]\n\
function salEchoI8(x: Int8) returns Int8\n  effects [ffi]\ndo\n  return c_echo_i8(x)\nend\n\
function salEchoU16(x: UInt16) returns UInt16\n  effects [ffi]\ndo\n  return c_echo_u16(x)\nend\n\
function entryNarrowAbi() returns Int\n  effects [ffi]\ndo\n  let a: Int8 = -1\n  let b: Int8 = -128\n  let c: UInt8 = 255\n  let d: Int16 = -1\n  let e: UInt16 = 65535\n  let combined = c_combine_narrow(a, b, c, d, e)\n  let r1: Int = salEchoI8(a) as Int\n  let r2: Int = c_echo_i8(b) as Int\n  let r3: Int = c_echo_u8(c) as Int\n  let r4: Int = c_echo_i16(d) as Int\n  let r5: Int = salEchoU16(e) as Int\n  return combined + r1 * 10 + r2 * 100 + r3 + r4 + r5\nend\n";

const NARROW_ABI_C: &str = "\
#include <stdint.h>\n#include <stdio.h>\n\
int64_t c_combine_narrow(int8_t a, int8_t b, uint8_t c, int16_t d, uint16_t e) {\n\
  return (int64_t)a * 1000000LL + (int64_t)b * 10000LL + (int64_t)c * 100LL + (int64_t)d + (int64_t)e;\n}\n\
int8_t c_echo_i8(int8_t x) { return x; }\n\
uint8_t c_echo_u8(uint8_t x) { return x; }\n\
int16_t c_echo_i16(int16_t x) { return x; }\n\
uint16_t c_echo_u16(uint16_t x) { return x; }\n\
extern int64_t entryNarrowAbi(void);\n\
extern int8_t salEchoI8(int8_t x);\n\
extern uint16_t salEchoU16(uint16_t x);\n\
int main(void) {\n\
  int64_t total = entryNarrowAbi();\n\
  int64_t direct = (int64_t)salEchoI8(-1) * 100000LL + (int64_t)salEchoU16(65535);\n\
  printf(\"%lld %lld\\n\", (long long)total, (long long)direct);\n  return 0;\n}\n";

#[test]
fn p1_1_narrow_int_signext_zeroext_c_abi_interop() {
    let module = check_sal(NARROW_ABI_SAL);
    let ir = emit_module_llvm_ir(&module, None).expect("emit NARROW_ABI_SAL");
    for needle in [
        "declare i64 @\"c_combine_narrow\"(i8 signext, i8 signext, i8 zeroext, i16 signext, i16 zeroext)",
        "declare signext i8 @\"c_echo_i8\"(i8 signext)",
        "declare zeroext i8 @\"c_echo_u8\"(i8 zeroext)",
        "declare signext i16 @\"c_echo_i16\"(i16 signext)",
        "declare zeroext i16 @\"c_echo_u16\"(i16 zeroext)",
        "define signext i8 @\"salEchoI8\"(i8 signext %p0)",
        "define zeroext i16 @\"salEchoU16\"(i16 zeroext %p0)",
        "call signext i8 @\"c_echo_i8\"(i8 signext ",
        "call zeroext i16 @\"c_echo_u16\"(i16 zeroext ",
    ] {
        assert!(ir.contains(needle), "missing `{needle}` in IR:\n{ir}");
    }

    if find_clang().is_none() {
        eprintln!("skipping live narrow-int C interop test: no clang found");
        return;
    }
    let expected_combined: i64 = -1_000_000 - 1_280_000 + 25_500 - 1 + 65_535;
    let expected_total: i64 = expected_combined - 10 - 12_800 + 255 - 1 + 65_535;
    let expected_direct: i64 = -100_000 + 65_535;

    let dir = TempDir::new("p1_1_narrow_abi");
    let c_path = dir.path().join("host.c");
    let c_obj = dir.path().join("host.o");
    fs::write(&c_path, NARROW_ABI_C).expect("write host.c");
    let status = Command::new("cc")
        .args(["-O3", "-c"])
        .arg(&c_path)
        .arg("-o")
        .arg(&c_obj)
        .status()
        .expect("compile host.c with cc -O3");
    assert!(status.success(), "cc -O3 host.c failed");

    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() })
            .expect("compile SAL LLVM object");
        let sal_obj = dir.path().join(format!("sal_{opt:?}.o"));
        let exe = dir.path().join(format!("interop_{opt:?}"));
        fs::write(&sal_obj, &art.object_bytes).expect("write sal object");
        let link = Command::new("cc")
            .arg(&sal_obj)
            .arg(&c_obj)
            .arg("-o")
            .arg(&exe)
            .status()
            .expect("link C + SAL interop binary");
        assert!(link.success(), "link failed for {opt:?}");
        let out = Command::new(&exe).output().expect("run interop binary");
        assert!(out.status.success(), "interop binary failed: {}", String::from_utf8_lossy(&out.stderr));
        let text = String::from_utf8_lossy(&out.stdout);
        let nums: Vec<i64> = text.split_whitespace().map(|s| s.parse().expect("parse i64")).collect();
        assert_eq!(nums, vec![expected_total, expected_direct], "narrow ABI mismatch under {opt:?}");
    }
}

const DIRECT_EXTERN_OOB_SAL: &str = "\
extern function sal_rt_bytes_new() returns Int\n\
extern function sal_rt_bytes_push(h: Int, b: Int) returns Int\n\
extern function sal_rt_bytes_get(h: Int, idx: Int) returns Int\n\
extern function sal_rt_bytes_drop(h: Int) returns Int\n\
extern function sal_rt_list_new() returns Int\n\
extern function sal_rt_list_push(h: Int, v: Int) returns Int\n\
extern function sal_rt_list_get(h: Int, idx: Int) returns Int\n\
extern function sal_rt_list_drop(h: Int) returns Int\n\
extern function sal_rt_map_new() returns Int\n\
extern function sal_rt_map_set(h: Int, k: Int, v: Int) returns Int\n\
extern function sal_rt_map_get(h: Int, k: Int) returns Int\n\
extern function sal_rt_map_drop(h: Int) returns Int\n\
extern function sal_rt_pool_new() returns Int\n\
extern function sal_rt_pool_alloc(h: Int, v: Int) returns Int\n\
extern function sal_rt_pool_free(h: Int, id: Int) returns Int\n\
extern function sal_rt_pool_get(h: Int, id: Int) returns Int\n\
extern function sal_rt_pool_drop(h: Int) returns Int\n\
extern function sal_rt_str_byte_at(s: String, idx: Int) returns Int\n\
extern function sal_rt_str_slice(s: String, start: Int, endIdx: Int) returns String\n\
function testBytesGet(idx: Int) returns Int\ndo\n  let b = sal_rt_bytes_new()\n  let _ = sal_rt_bytes_push(b, 41)\n  let v = sal_rt_bytes_get(b, idx)\n  let _ = sal_rt_bytes_drop(b)\n  return v\nend\n\
function testListGet(idx: Int) returns Int\ndo\n  let xs = sal_rt_list_new()\n  let _ = sal_rt_list_push(xs, 77)\n  let v = sal_rt_list_get(xs, idx)\n  let _ = sal_rt_list_drop(xs)\n  return v\nend\n\
function testMapGet(key: Int) returns Int\ndo\n  let m = sal_rt_map_new()\n  let _ = sal_rt_map_set(m, 5, 88)\n  let v = sal_rt_map_get(m, key)\n  let _ = sal_rt_map_drop(m)\n  return v\nend\n\
function testPoolGet(useStale: Int) returns Int\ndo\n  let p = sal_rt_pool_new()\n  let id = sal_rt_pool_alloc(p, 99)\n  if useStale != 0\n    let _ = sal_rt_pool_free(p, id)\n  end\n  let v = sal_rt_pool_get(p, id)\n  let _ = sal_rt_pool_drop(p)\n  return v\nend\n\
function testStrByteAt(idx: Int) returns Int\ndo\n  return sal_rt_str_byte_at(\"abc\", idx)\nend\n\
function testStrSlice(endIdx: Int) returns Int\ndo\n  let sub = sal_rt_str_slice(\"abc\", 0, endIdx)\n  return stringLength(sub)\nend\n";

#[test]
fn p1_2_direct_extern_oob_getters_trap_in_llvm_and_cranelift() {
    let ir = emit_module_llvm_ir(&common::native::raw_runtime_sal(DIRECT_EXTERN_OOB_SAL), None)
        .expect("emit DIRECT_EXTERN_OOB_SAL");
    assert!(
        ir.matches("sal_rt_take_arith_error").count() >= 6,
        "all 6 direct extern OOB getters must emit sal_rt_take_arith_error check:\n{ir}"
    );
    let rt_dir = TempDir::new("p1_2_rt");
    let archive = rt_dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&archive).expect("build libsal_rt.a");
    let cases: &[Case] = &[
        ("testBytesGet", &[0], NativeOutcome::Value(41)),
        ("testBytesGet", &[4], NativeOutcome::Trap),
        ("testListGet", &[0], NativeOutcome::Value(77)),
        ("testListGet", &[4], NativeOutcome::Trap),
        ("testMapGet", &[5], NativeOutcome::Value(88)),
        ("testMapGet", &[9], NativeOutcome::Trap),
        ("testPoolGet", &[0], NativeOutcome::Value(99)),
        ("testPoolGet", &[1], NativeOutcome::Trap),
        ("testStrByteAt", &[1], NativeOutcome::Value(98)),
        ("testStrByteAt", &[9], NativeOutcome::Trap),
        ("testStrSlice", &[2], NativeOutcome::Value(2)),
        ("testStrSlice", &[9], NativeOutcome::Trap),
    ];
    assert_all_backends("p1_2_extern_oob", DIRECT_EXTERN_OOB_SAL, cases, Some((&archive, &flags)));
}

const USER_SAL_TRAP_SAL: &str = "\
function sal_trap(x: Int) returns Int\n  effects none\ndo\n  return x * 2 + 2\nend\n\
function callUserTrap(x: Int) returns Int\n  effects none\ndo\n  return sal_trap(x)\nend\n\
function overflowTrap(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";

#[test]
fn p2_1_user_function_named_sal_trap_does_not_collide_with_internal_stub() {
    let ir = emit_module_llvm_ir(&check_sal(USER_SAL_TRAP_SAL), None)
        .expect("emit USER_SAL_TRAP_SAL");
    assert!(ir.contains("define i64 @\"sal_trap\"(i64 %p0)"), "missing user sal_trap:\n{ir}");
    assert!(
        ir.contains("define internal void @.sal.trap(i32 %code) cold noreturn nounwind"),
        "missing @.sal.trap stub:\n{ir}"
    );
    assert!(ir.contains("call void @.sal.trap(i32 1)"), "missing @.sal.trap call:\n{ir}");
    let cases: &[Case] = &[
        ("sal_trap", &[20], NativeOutcome::Value(42)),
        ("callUserTrap", &[20], NativeOutcome::Value(42)),
        ("overflowTrap", &[i64::MAX], NativeOutcome::Trap),
    ];
    assert_all_backends("p2_1_sal_trap", USER_SAL_TRAP_SAL, cases, None);
}

const TWO_FAST_LOOPS_SAL: &str = "\
function fastA(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + 1000000000000000000\n  end\n  return acc\nend\n\
function fastB(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + (i % 10) - 3\n  end\n  return acc\nend\n";

#[test]
fn p2_2_each_fast_loop_gets_distinct_loop_metadata() {
    let ir = emit_module_llvm_ir(&check_sal(TWO_FAST_LOOPS_SAL), None).expect("emit TWO_FAST_LOOPS_SAL");
    let ids: Vec<&str> = ir
        .lines()
        .filter_map(|l| l.split_once("!llvm.loop ").map(|(_, id)| id.trim()))
        .collect();
    assert_eq!(ids.len(), 2, "both fast loops must carry `!llvm.loop`:\n{ir}");
    assert_ne!(ids[0], ids[1], "fast loops must not share one loop ID:\n{ir}");
    for id in ids {
        let def = format!("\n{id} = distinct !{{{id}, ");
        assert!(ir.contains(&def), "missing self-referential `distinct` node for {id}:\n{ir}");
    }
}

const BOOL_FFI_SAL: &str = "\
extern function c_raw_bool(x: Int) returns Bool effects [ffi]\n\
function boolMatch(b: Bool) returns Int\n  effects none\ndo\n  match b\n    case true\n      return 7\n    case false\n      return 3\n  end\nend\n\
function boolAffine(b: Bool) returns Int\n  effects none\ndo\n  var r = 0\n  match b\n    case true\n      r = 10\n    case false\n      r = 4\n  end\n  return r\nend\n\
function viaExtern(x: Int) returns Int effects [ffi]\ndo\n  match c_raw_bool(x)\n    case true\n      return 7\n    case false\n      return 3\n  end\nend\n";

const BOOL_FFI_C: &str = "\
#include <stdint.h>\n#include <stdio.h>\n\
extern int64_t boolMatch(int64_t b);\nextern int64_t boolAffine(int64_t b);\nextern int64_t viaExtern(int64_t x);\n\
int64_t c_raw_bool(int64_t x) { return x; }\n\
int main(int argc, char **argv) {\n  (void)argv;\n  volatile int64_t in[4] = {0, 1, 2, 256};\n\
  for (int i = 0; i < 4; i++) printf(\"%lld %lld %lld\\n\", (long long)boolMatch(in[i] + argc - 1),\n\
    (long long)boolAffine(in[i] + argc - 1), (long long)viaExtern(in[i] + argc - 1));\n  return 0;\n}\n";

#[test]
fn p2_3_non_canonical_bool_words_from_c_read_as_true() {
    let module = check_sal(BOOL_FFI_SAL);
    let ir = emit_module_llvm_ir(&module, None).expect("emit BOOL_FFI_SAL");
    assert!(ir.contains("icmp ne i64 %p0, 0"), "exported Bool param must be normalized:\n{ir}");
    if find_clang().is_none() {
        eprintln!("skipping live Bool FFI test: no clang found");
        return;
    }
    let dir = TempDir::new("p2_3_bool_ffi");
    let c_path = dir.path().join("host.c");
    let c_obj = dir.path().join("host.o");
    fs::write(&c_path, BOOL_FFI_C).expect("write host.c");
    let status = Command::new("cc").args(["-O1", "-c"]).arg(&c_path).arg("-o").arg(&c_obj).status().expect("cc host.c");
    assert!(status.success(), "cc host.c failed");
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, entries: None, ..LlvmBuildOptions::default() }).expect("compile SAL object");
        let sal_obj = dir.path().join(format!("sal_{opt:?}.o"));
        let exe = dir.path().join(format!("bool_{opt:?}"));
        fs::write(&sal_obj, &art.object_bytes).expect("write sal object");
        let link = Command::new("cc").arg(&sal_obj).arg(&c_obj).arg("-o").arg(&exe).status().expect("link");
        assert!(link.success(), "link failed for {opt:?}");
        let out = Command::new(&exe).output().expect("run Bool FFI binary");
        assert!(out.status.success(), "Bool FFI binary crashed under {opt:?}: {:?}", out.status);
        let text = String::from_utf8_lossy(&out.stdout);
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines, ["3 4 3", "7 10 7", "7 10 7", "7 10 7"], "Bool 0/1/2/256 under {opt:?}");
    }
}

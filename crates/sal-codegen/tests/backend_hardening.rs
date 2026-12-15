mod backend_hardening_helpers;
mod common;

use backend_hardening_helpers::cluster2::{CLUSTER2_C_MAIN, CLUSTER2_SAL, DECIMAL_CLEANUP_SAL};
use backend_hardening_helpers::{
    CLUSTER1_C_MAIN, CLUSTER1_SAL, CLUSTER3_C_MAIN, CLUSTER3_SAL, CLUSTER4_SAL,
};
use common::{check_sal, compile_and_link_aot, lock_and_reset, run_aot_case, run_node_wasm};
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::wasm::run_wasm_with_runtime;
use sal_codegen::{JitError, WasmError, compile_module_native, compile_module_wasm};

#[test]
fn cluster1_checked_int_arith_and_narrowing_jit_and_wasm() {
    let module = check_sal(CLUSTER1_SAL);
    let jit = compile_module_native(&module).expect("JIT compile cluster1");

    for (f, args) in [("u8Add", &[255u8, 1][..]), ("u8Sub", &[0, 1]), ("u8Mul", &[20, 20])] {
        assert!(matches!(jit.call_u8(f, args), Err(JitError::RuntimeTrap { .. })), "JIT {f}");
    }
    for (f, args) in [
        ("i8Add", &[127i8, 1][..]), ("i8Sub", &[-128, 1]), ("i8Div", &[-128, -1]),
        ("i8Rem", &[-128, -1]), ("i8Neg", &[-128]),
    ] {
        assert!(matches!(jit.call_i8(f, args), Err(JitError::RuntimeTrap { .. })), "JIT {f}");
    }
    assert!(matches!(jit.call_i16("i16Add", &[i16::MAX, 1]), Err(JitError::RuntimeTrap { .. })));
    assert!(matches!(jit.call_u16("u16Sub", &[0, 1]), Err(JitError::RuntimeTrap { .. })));
    assert!(matches!(jit.call_i32("i32Mul", &[100_000, 100_000]), Err(JitError::RuntimeTrap { .. })));
    assert!(matches!(jit.call_u32("u32Add", &[u32::MAX, 1]), Err(JitError::RuntimeTrap { .. })));
    for (f, args) in [
        ("i64Add", &[i64::MAX, 1][..]), ("i64Sub", &[i64::MIN, 1]), ("i64Mul", &[i64::MAX, 2]),
        ("i64Mul", &[i64::MIN, -1]), ("i64Div", &[i64::MIN, -1]), ("i64Rem", &[i64::MIN, -1]),
        ("i64Div", &[10, 0]), ("i64Rem", &[10, 0]), ("i64Neg", &[i64::MIN]),
        ("castI16ToI8", &[128]), ("castI16ToI8", &[-129]), ("castI8ToU8", &[-1]),
        ("castU8ToI8", &[128]), ("castI64ToU64", &[-1]),
    ] {
        assert!(matches!(jit.call_i64(f, args), Err(JitError::RuntimeTrap { .. })), "JIT {f} {args:?}");
    }
    for (f, args) in [
        ("u64Add", &[u64::MAX, 1][..]), ("u64Sub", &[0, 1]), ("u64Mul", &[u64::MAX, 2]),
        ("u64Div", &[10, 0]), ("u64Rem", &[10, 0]),
        ("castU64ToI64", &[1u64 << 63]), ("castU64ToU8", &[300]),
    ] {
        assert!(matches!(jit.call_u64(f, args), Err(JitError::RuntimeTrap { .. })), "JIT {f} {args:?}");
    }
    // Valid calls immediately after traps succeed (sticky error flag properly cleared).
    assert_eq!(jit.call_u8("u8Add", &[200, 55]).expect("u8 ok"), 255);
    assert_eq!(jit.call_i8("i8Div", &[-128, 2]).expect("i8 div ok"), -64);
    assert_eq!(jit.call_i64("i64Mul", &[-2, 1i64 << 62]).expect("i64 MIN ok"), i64::MIN);
    assert_eq!(jit.call_i64("castI16ToI8", &[-128]).expect("i8 min"), -128);
    assert_eq!(jit.call_i64("castI16ToI8", &[127]).expect("i8 max"), 127);
    assert_eq!(jit.call_i64("castU8ToU16", &[255]).expect("u8->u16"), 255);

    let wasm = compile_module_wasm(&module).expect("WASM compile cluster1");
    run_node_wasm(
        &wasm.bytes,
        "const MIN64 = -(1n << 63n), MAX64 = (1n << 63n) - 1n, MAXU64 = (1n << 64n) - 1n;\n\
         for (const [k, fn] of [\n\
           ['u8Add', () => e.u8Add(255, 1)], ['u8Sub', () => e.u8Sub(0, 1)],\n\
           ['u8Mul', () => e.u8Mul(20, 20)], ['i8Add', () => e.i8Add(127, 1)],\n\
           ['i8Sub', () => e.i8Sub(-128, 1)], ['i8Div', () => e.i8Div(-128, -1)],\n\
           ['i8Rem', () => e.i8Rem(-128, -1)], ['i8Neg', () => e.i8Neg(-128)],\n\
           ['i16Add', () => e.i16Add(32767, 1)], ['u16Sub', () => e.u16Sub(0, 1)],\n\
           ['i32Mul', () => e.i32Mul(100000, 100000)], ['u32Add', () => e.u32Add(0xFFFFFFFF, 1)],\n\
           ['i64Add', () => e.i64Add(MAX64, 1n)], ['i64Sub', () => e.i64Sub(MIN64, 1n)],\n\
           ['i64Mul', () => e.i64Mul(MAX64, 2n)], ['i64MulMin', () => e.i64Mul(MIN64, -1n)],\n\
           ['i64DivMin', () => e.i64Div(MIN64, -1n)], ['i64RemMin', () => e.i64Rem(MIN64, -1n)],\n\
           ['i64Div0', () => e.i64Div(10n, 0n)], ['i64Rem0', () => e.i64Rem(10n, 0n)],\n\
           ['i64Neg', () => e.i64Neg(MIN64)], ['u64Add', () => e.u64Add(MAXU64, 1n)],\n\
           ['u64Sub', () => e.u64Sub(0n, 1n)], ['u64Mul', () => e.u64Mul(MAXU64, 2n)],\n\
           ['u64Div0', () => e.u64Div(10n, 0n)], ['u64Rem0', () => e.u64Rem(10n, 0n)],\n\
           ['castI16ToI8 hi', () => e.castI16ToI8(128n)], ['castI16ToI8 lo', () => e.castI16ToI8(-129n)],\n\
           ['castI8ToU8', () => e.castI8ToU8(-1n)], ['castU8ToI8', () => e.castU8ToI8(128n)],\n\
           ['castI64ToU64', () => e.castI64ToU64(-1n)], ['castU64ToI64', () => e.castU64ToI64(1n << 63n)],\n\
           ['castU64ToU8', () => e.castU64ToU8(300n)],\n\
         ]) mustTrap(k, fn);\n\
         if (e.u8Add(200, 55) !== 255 || e.i8Div(-128, 2) !== -64) throw new Error('sub64 ok');\n\
         if (e.i64Mul(-2n, 1n << 62n) !== MIN64) throw new Error('i64 MIN ok');\n\
         if (e.castI16ToI8(-128n) !== -128n || e.castI16ToI8(127n) !== 127n) throw new Error('narrow ok');\n\
         if (e.castU8ToU16(255n) !== 255n) throw new Error('u8->u16 ok');",
    );
}

#[test]
fn cluster1_checked_int_arith_and_narrowing_aot() {
    let module = check_sal(CLUSTER1_SAL);
    let (_dir, exe) = compile_and_link_aot(&module, CLUSTER1_C_MAIN, "c1", None);
    assert!(run_aot_case(&exe, "0").status.success(), "AOT valid boundary cases failed");
    for case_id in 1..=23 {
        let out = run_aot_case(&exe, &case_id.to_string());
        assert!(!out.status.success(), "AOT cluster1 case {case_id} should have trapped");
    }
}

#[test]
fn cluster2_decimal_jit_exactness_and_wasm_aot_fail_closed() {
    let _guard = lock_and_reset();
    let module = check_sal(CLUSTER2_SAL);
    let jit = compile_module_native(&module).expect("JIT compile cluster2");
    let big_u64 = (1u64 << 63) + 5;

    let jit_money = jit.call_i64("decMoneyExact", &[]).expect("JIT decMoneyExact");
    let jit_rt = jit.call_u64("u64DecRoundtrip", &[big_u64]).expect("JIT u64 dec");
    let jit_pos = jit.call_u64("u64DecPositive", &[big_u64]).expect("JIT u64 dec > 0");
    let jit_i8 = jit.call_i64("decToI8", &[127]).expect("JIT dec->i8");
    let jit_u8 = jit.call_i64("decToU8", &[255]).expect("JIT dec->u8");
    assert_eq!(jit_money, 1);
    assert_eq!(jit_rt, big_u64);
    assert_eq!(jit_pos, 1);
    assert_eq!(jit_i8, 127);
    assert_eq!(jit_u8, 255);
    for (f, args) in [
        ("decToI8", &[300i64][..]), ("decToI8", &[-129]), ("decToU8", &[-1]), ("decToU8", &[256]),
        ("decMulOverflow", &[]), ("floatDivToDec", &[1, 0]), ("floatDivToDec", &[0, 0]),
    ] {
        assert!(matches!(jit.call_i64(f, args), Err(JitError::RuntimeTrap { .. })), "JIT {f} {args:?}");
    }
    assert!(matches!(jit.call_u64("decNegToU64", &[]), Err(JitError::RuntimeTrap { .. })));
    assert_eq!(jit.call_i64("decToI8", &[42]).expect("JIT post-trap ok"), 42);
    assert_eq!(sal_rt_live_allocations(), 0, "cluster2 JIT must not leak Decimal handles");

    // WASM exact Decimal128 parity (JIT == WASM) + trap parity + zero handle leaks.
    let wasm = compile_module_wasm(&module).expect("WASM compile cluster2");
    assert_eq!(run_wasm_with_runtime(&wasm.bytes, "decMoneyExact", &[]).expect("WASM money"), jit_money);
    assert_eq!(
        run_wasm_with_runtime(&wasm.bytes, "u64DecRoundtrip", &[big_u64.cast_signed()])
            .expect("WASM u64 dec")
            .cast_unsigned(),
        jit_rt
    );
    assert_eq!(
        run_wasm_with_runtime(&wasm.bytes, "u64DecPositive", &[big_u64.cast_signed()])
            .expect("WASM u64 dec > 0")
            .cast_unsigned(),
        jit_pos
    );
    assert_eq!(run_wasm_with_runtime(&wasm.bytes, "decToI8", &[127]).expect("WASM i8"), jit_i8);
    assert_eq!(run_wasm_with_runtime(&wasm.bytes, "decToU8", &[255]).expect("WASM u8"), jit_u8);
    assert_eq!(sal_rt_live_allocations(), 0, "cluster2 WASM valid calls leaked handles");
    for (f, args) in [
        ("decToI8", &[300i64][..]), ("decToI8", &[-129]), ("decToU8", &[-1]), ("decToU8", &[256]),
        ("decNegToU64", &[]), ("decMulOverflow", &[]), ("floatDivToDec", &[1, 0]), ("floatDivToDec", &[0, 0]),
    ] {
        let res = run_wasm_with_runtime(&wasm.bytes, f, args);
        assert!(matches!(res, Err(WasmError::Trap { .. })), "WASM {f} {args:?} must trap, got {res:?}");
        assert_eq!(sal_rt_live_allocations(), 0, "WASM {f} leaked handles");
    }
    assert_eq!(run_wasm_with_runtime(&wasm.bytes, "decToI8", &[42]).expect("WASM post-trap"), 42);
    assert_eq!(sal_rt_live_allocations(), 0, "cluster2 WASM post-trap leaked handles");

    // AOT exact Decimal128 parity (JIT == WASM == AOT) + trap parity + zero leaks in binary.
    let (_dir, exe) = compile_and_link_aot(&module, CLUSTER2_C_MAIN, "c2", None);
    let ok = run_aot_case(&exe, "0");
    assert!(
        ok.status.success(),
        "AOT cluster2 valid cases failed ({}): {}",
        ok.status,
        String::from_utf8_lossy(&ok.stderr)
    );
    for case_id in 1..=8 {
        let out = run_aot_case(&exe, &case_id.to_string());
        assert!(!out.status.success(), "AOT cluster2 trap case {case_id} should have trapped");
    }
    assert_eq!(sal_rt_live_allocations(), 0, "cluster2 final host allocations must be zero");
}

#[test]
fn cluster3_float_casts_and_contextual_record_field_widths() {
    let module = check_sal(CLUSTER3_SAL);
    let jit = compile_module_native(&module).expect("JIT cluster3");
    assert_eq!(jit.call_i64("litF64ToInt", &[]).expect("1.5 as Int"), 1);
    assert_eq!(jit.call_i64("litNegF64ToInt", &[]).expect("-1.5 as Int"), -1);
    assert!((jit.call_f32("litIntToF32", &[]).expect("1 as Float32") - 1.0).abs() < 1e-6);
    assert_eq!(jit.call_i64("litIntToF32Math", &[]).expect("f32 math"), 3);
    assert_eq!(jit.call_i64("divF64ToI8", &[1279, 10]).expect("127.9->i8"), 127);
    assert_eq!(jit.call_i64("divF64ToI8", &[-1289, 10]).expect("-128.9->i8"), -128);
    assert_eq!(jit.call_i64("divF64ToU8", &[2559, 10]).expect("255.9->u8"), 255);
    assert_eq!(jit.call_i64("cmpBoxU8", &[0]).expect("cmp 0"), 0);
    assert_eq!(jit.call_i64("cmpBoxU8", &[1]).expect("cmp 1"), 0);
    assert_eq!(jit.call_i64("cmpBoxU8", &[200]).expect("cmp 200"), 1);
    for (fn_name, a, b) in [
        ("divF64ToInt", 1, 0), ("divF64ToInt", -1, 0), ("divF64ToInt", 0, 0),
        ("divF64ToI8", 128, 1), ("divF64ToI8", -129, 1), ("divF64ToU8", -1, 1),
        ("divF64ToU8", 256, 1), ("divF32ToI8", 128, 1), ("divF32ToU8", 256, 1),
        ("divF32ToU8", 1, 0),
    ] {
        assert!(matches!(jit.call_i64(fn_name, &[a, b]), Err(JitError::RuntimeTrap { .. })), "JIT {fn_name}({a},{b})");
    }

    let wasm = compile_module_wasm(&module).expect("WASM cluster3");
    run_node_wasm(
        &wasm.bytes,
        "if (e.litF64ToInt() !== 1n || e.litNegF64ToInt() !== -1n) throw new Error('f64 lit');\n\
         if (Math.abs(e.litIntToF32() - 1.0) > 1e-6 || e.litIntToF32Math() !== 3n) throw new Error('f32 lit');\n\
         if (e.divF64ToI8(1279n, 10n) !== 127n || e.divF64ToI8(-1289n, 10n) !== -128n) throw new Error('f64->i8');\n\
         if (e.divF64ToU8(2559n, 10n) !== 255n) throw new Error('f64->u8');\n\
         if (e.cmpBoxU8(0n) !== 0n || e.cmpBoxU8(1n) !== 0n || e.cmpBoxU8(200n) !== 1n) throw new Error('box cmp');\n\
         for (const [k, fn] of [\n\
           ['+Inf', () => e.divF64ToInt(1n, 0n)], ['-Inf', () => e.divF64ToInt(-1n, 0n)],\n\
           ['NaN', () => e.divF64ToInt(0n, 0n)], ['128->i8', () => e.divF64ToI8(128n, 1n)],\n\
           ['-129->i8', () => e.divF64ToI8(-129n, 1n)], ['-1->u8', () => e.divF64ToU8(-1n, 1n)],\n\
           ['256->u8', () => e.divF64ToU8(256n, 1n)], ['f32 128->i8', () => e.divF32ToI8(128n, 1n)],\n\
           ['f32 256->u8', () => e.divF32ToU8(256n, 1n)], ['f32 +Inf->u8', () => e.divF32ToU8(1n, 0n)],\n\
         ]) mustTrap(k, fn);",
    );

    let (_dir, exe) = compile_and_link_aot(&module, CLUSTER3_C_MAIN, "c3", None);
    assert!(run_aot_case(&exe, "0").status.success(), "AOT cluster3 valid cases failed");
    for case_id in 1..=10 {
        assert!(!run_aot_case(&exe, &case_id.to_string()).status.success(), "AOT cluster3 case {case_id} must trap");
    }
}

#[test]
fn cluster4_aot_and_jit_short_circuit_scoping_records_choices_match() {
    let module = check_sal(CLUSTER4_SAL);
    let jit = compile_module_native(&module).expect("JIT cluster4");
    assert_eq!(jit.call_i64("shortCircuitAndScoping", &[0]).expect("jit sc 0"), 216);
    assert_eq!(jit.call_i64("shortCircuitAndScoping", &[2]).expect("jit sc 2"), 316);
    // p=(11,29), q=(29,11), c=Left(12)->120, pairC=Two(8,3)->83, match 2->4, outer=3 => 113139
    assert_eq!(jit.call_i64("recordsChoicesMatch", &[]).expect("jit rcm"), 113_139);

    let c_main = r#"
#include <stdint.h>
extern int64_t shortCircuitAndScoping(int64_t);
extern int64_t recordsChoicesMatch(void);
int main(void) {
    if (shortCircuitAndScoping(0) != 216) return 1;
    if (shortCircuitAndScoping(2) != 316) return 2;
    if (recordsChoicesMatch() != 113139) return 3;
    return 0;
}
"#;
    let (_dir, exe) = compile_and_link_aot(&module, c_main, "c4", None);
    assert!(run_aot_case(&exe, "0").status.success(), "AOT cluster4 failed");
}

#[test]
fn cluster5_and_6_wasm_fixes_self_aliasing_and_jit_safety() {
    let wasm_src = r#"
record Counter
  n: Int
end
record Pair
  a: Int
  b: Int
end
function bump(edit c: Counter) returns Unit
do
  c.n = c.n + 7
  return
end
function bumpAndReturn(edit c: Counter) returns Unit do return bump(edit c) end
function swap(p: Pair) returns Pair do return Pair(a: p.b, b: p.a) end
function runUnitAndSelfAlias() returns Int
do
  let mut c = Counter(n: 5)
  bumpAndReturn(edit c)
  let mut p = Pair(a: 4, b: 9)
  p = Pair(a: p.b, b: p.a)
  p = swap(p)
  return c.n * 100 + p.a * 10 + p.b
end
function multiStmtMatch(k: Int, b_raw: Int, flag: Bool) returns Int
do
  let b: UInt8 = b_raw as UInt8
  let outer = 10
  let mut acc = 0
  match k
    case 1
      let outer = 100
      acc = acc + outer
    case 2
      let step = 20
      acc = acc + step + 5
    else
      acc = acc + 1
  end
  match b
    case 200
      let add = 7
      acc = acc + add
    else
      acc = acc + 0
  end
  match flag
    case true
      return acc + outer
    case false
      return acc - outer
  end
  return -999
end
"#;
    let wasm_mod = check_sal(wasm_src);
    let jit = compile_module_native(&wasm_mod).expect("JIT cluster5");
    assert_eq!(jit.call_i64("runUnitAndSelfAlias", &[]).expect("jit unit/alias"), 1249);
    assert_eq!(jit.call_i64("multiStmtMatch", &[1, 200, 1]).expect("jit match 1"), 117);
    assert_eq!(jit.call_i64("multiStmtMatch", &[2, 5, 0]).expect("jit match 2"), 15);

    let wasm = compile_module_wasm(&wasm_mod).expect("WASM cluster5");
    run_node_wasm(
        &wasm.bytes,
        "if (e.runUnitAndSelfAlias() !== 1249n) throw new Error('unit/alias=' + e.runUnitAndSelfAlias());\n\
         if (e.multiStmtMatch(1n, 200n, 1n) !== 117n) throw new Error('match1');\n\
         if (e.multiStmtMatch(2n, 5n, 0n) !== 15n) throw new Error('match2');",
    );

    let mem_mod = check_sal("function memory() returns Int do return 1 end");
    assert!(
        matches!(compile_module_wasm(&mem_mod), Err(WasmError::Lower { .. })),
        "WASM must reject SAL function named `memory`"
    );

    let ext_mod = check_sal(
        "extern function missing_host_fn(x: Int) returns Int effects [ffi]\n\
         function callMissing(x: Int) returns Int effects [ffi] do return missing_host_fn(x) end",
    );
    assert!(
        matches!(compile_module_native(&ext_mod), Err(JitError::Module(_))),
        "JIT must cleanly reject unresolved extern function without panicking"
    );
}

#[test]
fn jit_decimal_frame_cleanup_zero_leaks() {
    let _guard = lock_and_reset();
    let jit = compile_module_native(&check_sal(DECIMAL_CLEANUP_SAL)).expect("JIT compile decimal cleanup");
    for _ in 0..5 {
        assert_eq!(jit.call_i64("sumCheck", &[]).expect("sumCheck"), 1);
        assert_eq!(sal_rt_live_allocations(), 0, "sumCheck leaked handles");
        assert_eq!(jit.call_i64("builtinMantissa", &[]).expect("builtinMantissa"), 2);
        assert_eq!(sal_rt_live_allocations(), 0, "builtinMantissa leaked handles");
        assert_eq!(jit.call_i64("callMakeDec", &[]).expect("callMakeDec"), 3);
        assert_eq!(sal_rt_live_allocations(), 0, "callMakeDec leaked handles");
        assert_eq!(jit.call_i64("useAggregates", &[]).expect("useAggregates"), 5);
        assert_eq!(sal_rt_live_allocations(), 0, "useAggregates leaked handles");
        let peak = jit.call_i64("loopAggregates", &[]).expect("loopAggregates");
        assert!(peak <= 30, "callee aggregate temps accumulated mid-loop: peak={peak}");
        assert_eq!(sal_rt_live_allocations(), 0, "loopAggregates leaked handles");
        assert!(matches!(jit.call_i64("decTrap", &[]), Err(JitError::RuntimeTrap { .. })));
        assert_eq!(sal_rt_live_allocations(), 0, "decTrap leaked handles");
    }
}

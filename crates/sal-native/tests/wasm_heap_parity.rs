//! JIT <-> WebAssembly differential parity through `common::wasm_parity`: zero-alloc integer,
//! checked `Int32`, record, array, `rodata` LUT and `Decimal` host-runtime fixtures must give the
//! Cranelift JIT's exact value or trap on WASM. Heap containers add their cases here as they land.

mod common;

use common::wasm_parity::{JitWasmPair, Outcome, assert_jit_wasm_i64_eq, assert_jit_wasm_trap, jit_bytes, jit_string};
use common::check_sal;
use sal_native::compile_module_native;

const SCALAR_SAL: &str = "\
function addInt(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a + b\nend\n\
function divInt(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a / b\nend\n\
function sumTo(n: Int) returns Int\n  effects none\ndo\n  var acc = 0\n  var i = 0\n  while i < n\n    i = i + 1\n    acc = acc + i\n  end\n  return acc\nend\n\
function addI32(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n  return a + b\nend\n\
function mulI32(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n  return a * b\nend\n";

const AGG_SAL: &str = "\
record Pt\n  x: Int\n  y: Int\nend\n\
function makePt(x: Int, y: Int) returns Pt\n  effects none\ndo\n  return Pt(x: x, y: y)\nend\n\
function manhattan(x: Int, y: Int) returns Int\n  effects none\ndo\n  let p = makePt(x, y)\n  return p.x - p.y\nend\n\
function arrAt(a: Int, i: Int) returns Int\n  effects none\ndo\n\
  var arr: Array<Int, 4> = [a, a + 1, a + 2, a + 3]\n  arraySet(edit arr, 0, 10)\n  return arrayGet(arr, i)\nend\n\
function lutI32(i: Int) returns Int32\n  effects none\ndo\n\
  let tbl: Array<Int32, 5> = [14180406 as Int32, -2147483648 as Int32, 0 as Int32, 42 as Int32, 2147483647 as Int32]\n\
  return arrayGet(tbl, i)\nend\n\
function lut(i: Int) returns Int\n  effects none\ndo\n  return lutI32(i) as Int\nend\n";

const DECIMAL_SAL: &str = "\
function decRound(a: Int, b: Int) returns Int\n  effects none\ndo\n\
  let x: Decimal = decimalFromScaled(a, 2)\n  let y: Decimal = decimalFromScaled(b, 1)\n  return ((x + y) * 100.0) as Int\nend\n\
function decOverflow() returns Int\n  effects none\ndo\n  let a: Decimal = 1000000000000000000\n  return (a * a) as Int\nend\n";

#[test]
fn scalar_and_checked_i32_match_jit() {
    let pair = JitWasmPair::new(SCALAR_SAL);
    for (a, b) in [(0, 0), (40, 2), (-7, 3), (i64::MAX - 1, 1), (i64::MIN, 0)] {
        assert_eq!(pair.assert_i64_eq("addInt", &[a, b]), a + b);
    }
    pair.assert_trap("addInt", &[i64::MAX, 1]);
    pair.assert_trap("addInt", &[i64::MIN, -1]);
    assert_eq!(pair.assert_i64_eq("divInt", &[-7, 2]), -3);
    pair.assert_trap("divInt", &[1, 0]);
    pair.assert_trap("divInt", &[i64::MIN, -1]);
    assert_eq!(pair.assert_i64_eq("sumTo", &[100]), 5050);
    assert_eq!(pair.assert_i64_eq("addI32", &[2_147_483_646, 1]), 2_147_483_647);
    pair.assert_trap("addI32", &[2_147_483_647, 1]);
    pair.assert_trap("mulI32", &[65_536, 65_536]);
    assert_eq!(pair.assert_i64_eq("mulI32", &[-46_340, 46_340]), -2_147_395_600);
}

#[test]
fn records_arrays_and_rodata_match_jit() {
    let pair = JitWasmPair::new(AGG_SAL);
    assert_eq!(pair.assert_i64_eq("manhattan", &[3, 4]), -1);
    assert_eq!(pair.assert_i64_eq("arrAt", &[5, 0]), 10);
    assert_eq!(pair.assert_i64_eq("arrAt", &[5, 3]), 8);
    pair.assert_trap("arrAt", &[5, 4]);
    pair.assert_trap("arrAt", &[5, -1]);
    let lut: Vec<i64> = (0..5).map(|i| pair.assert_i64_eq("lut", &[i])).collect();
    assert_eq!(lut, [14_180_406, -2_147_483_648, 0, 42, 2_147_483_647]);
    pair.assert_trap("lut", &[5]);
}

#[test]
fn decimal_host_runtime_matches_jit() {
    assert_eq!(assert_jit_wasm_i64_eq(DECIMAL_SAL, "decRound", &[125, 5]), 175);
    assert_jit_wasm_trap(DECIMAL_SAL, "decOverflow", &[]);
}

#[test]
fn jit_heap_readers_decode_strings_and_bytes() {
    // The JIT half of `assert_jit_wasm_str_eq` / `_bytes_eq`; the WASM half lands with the heap.
    let src = "function hello() returns String\n  effects none\ndo\n  return \"h\u{e9}llo \u{1f980}\"\nend\n\
               function blob() returns Bytes\n  effects [alloc]\ndo\n  return bytesFromString(\"AZ\")\nend\n";
    let jit = compile_module_native(&check_sal(src)).unwrap_or_else(|e| panic!("JIT: {e}"));
    assert_eq!(String::from_utf8(jit_string(&jit, "hello", &[])).ok().as_deref(), Some("h\u{e9}llo \u{1f980}"));
    assert_eq!(jit_bytes(&jit, "blob", &[]), b"AZ");
}

#[test]
fn outcome_reports_traps_distinctly_from_values() {
    let pair = JitWasmPair::new(SCALAR_SAL);
    assert_eq!(pair.jit_outcome("divInt", &[1, 0]), Outcome::Trap);
    assert_eq!(pair.jit_outcome("divInt", &[9, 3]), Outcome::Value(3));
    if let Some(wasm) = pair.wasm_outcome("divInt", &[1, 0]) {
        assert_eq!(wasm, Outcome::Trap);
    }
}

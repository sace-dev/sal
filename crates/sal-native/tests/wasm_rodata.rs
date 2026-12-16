//! Static `rodata` (WASM Section 11 active data segment) tests for immutable constant scalar
//! array literals: exact reads across scalar types and repeated calls, deduplication, immutability
//! under `var` / `edit` / `arraySet` / `sret`, `Secret<T>` exclusion, and Code-section shrinkage.

mod common;

use common::{check_sal, node_available, parse_wasm_sections, run_node_wasm, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;
use sal_native::wasm::run_wasm_with_runtime;

const SCALAR_TABLES_SAL: &str = "\
function lutI32(i: Int) returns Int32\n\
  effects none\n\
do\n\
  let tbl: Array<Int32, 5> = [14180406 as Int32, -2147483648 as Int32, 0 as Int32, 42 as Int32, 2147483647 as Int32]\n\
  return arrayGet(tbl, i)\n\
end\n\
function lutI64(i: Int) returns Int64\n\
  effects none\n\
do\n\
  let font: Array<Int64, 4> = [1043142938685340527, -9223372036854775807, 0, 9223372036854775807]\n\
  return arrayGet(font, i)\n\
end\n\
function lutU8(i: Int) returns Int\n\
  effects none\n\
do\n\
  return arrayGet([0 as UInt8, 7 as UInt8, 128 as UInt8, 255 as UInt8, 42 as UInt8], i) as Int\n\
end\n\
function lutMore(i: Int) returns Int\n\
  effects none\n\
do\n\
  let i8s: Array<Int8, 3> = [-128 as Int8, 0 as Int8, 127 as Int8]\n\
  let i16s: Array<Int16, 3> = [-32768 as Int16, 1234 as Int16, 32767 as Int16]\n\
  let u16s: Array<UInt16, 3> = [0 as UInt16, 40000 as UInt16, 65535 as UInt16]\n\
  let u32s: Array<UInt32, 3> = [1 as UInt32, 3000000000 as UInt32, 4294967295 as UInt32]\n\
  let u64s: Array<UInt64, 3> = [5 as UInt64, 99 as UInt64, 1000 as UInt64]\n\
  let bs: Array<Bool, 3> = [true, false, true]\n\
  let flag = if arrayGet(bs, i)\n\
    1\n\
  else\n\
    0\n\
  end\n\
  let s1 = (arrayGet(i8s, i) as Int) + (arrayGet(i16s, i) as Int) + (arrayGet(u16s, i) as Int)\n\
  let s2 = (arrayGet(u32s, i) as Int) + (arrayGet(u64s, i) as Int) + flag\n\
  return s1 + s2\n\
end\n\
function lutFloat(i: Int) returns Float64\n\
  effects none\n\
do\n\
  let f32s: Array<Float32, 3> = [1.5 as Float32, -2.25 as Float32, 0.5 as Float32]\n\
  let f64s: Array<Float64, 3> = [10.25, -0.5, 100.75]\n\
  return (arrayGet(f32s, i) as Float64) + arrayGet(f64s, i)\n\
end\n";

#[test]
fn rodata_reads_exact_values_across_scalar_types_and_repeated_calls() {
    let module = check_sal(SCALAR_TABLES_SAL);
    let artifact = compile_module_wasm(&module).expect("compile scalar tables to wasm");
    let sections = parse_wasm_sections(&artifact.bytes);
    let ids: Vec<u8> = sections.iter().map(|(id, _)| *id).collect();
    assert_eq!(ids, vec![1, 3, 5, 6, 7, 10, 11], "expected active Section 11 data segment");
    if !node_available() {
        return;
    }
    for _ in 0..3 {
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI32", &[0]).expect("lutI32(0)"), 14_180_406);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI32", &[1]).expect("lutI32(1)"), i64::from(i32::MIN));
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI32", &[4]).expect("lutI32(4)"), i64::from(i32::MAX));
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI64", &[0]).expect("lutI64(0)"), 1_043_142_938_685_340_527);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI64", &[1]).expect("lutI64(1)"), -9_223_372_036_854_775_807);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutI64", &[3]).expect("lutI64(3)"), i64::MAX);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutU8", &[0]).expect("lutU8(0)"), 0);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutU8", &[2]).expect("lutU8(2)"), 128);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutU8", &[3]).expect("lutU8(3)"), 255);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutU8", &[4]).expect("lutU8(4)"), 42);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutMore", &[0]).expect("lutMore(0)"), -32_889);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutMore", &[1]).expect("lutMore(1)"), 3_000_041_333);
        assert_eq!(run_wasm_with_runtime(&artifact.bytes, "lutMore", &[2]).expect("lutMore(2)"), 4_295_066_725);
        let f0 = f64::from_bits(run_wasm_with_runtime(&artifact.bytes, "lutFloat", &[0]).expect("lutFloat(0)").cast_unsigned());
        let f1 = f64::from_bits(run_wasm_with_runtime(&artifact.bytes, "lutFloat", &[1]).expect("lutFloat(1)").cast_unsigned());
        let f2 = f64::from_bits(run_wasm_with_runtime(&artifact.bytes, "lutFloat", &[2]).expect("lutFloat(2)").cast_unsigned());
        assert_eq!(f0, 11.75);
        assert_eq!(f1, -2.75);
        assert_eq!(f2, 101.25);
    }
    assert!(run_wasm_with_runtime(&artifact.bytes, "lutU8", &[5]).is_err(), "oob read must still trap");
    assert!(run_wasm_with_runtime(&artifact.bytes, "lutI32", &[-1]).is_err(), "negative index must still trap");
}

const MUTATION_ISOLATION_SAL: &str = "\
function bumpFirst(edit arr: Array<Int, 3>) returns Unit\n\
  effects none\n\
do\n\
  arraySet(edit arr, 0, arrayGet(arr, 0) + 50)\n\
end\n\
function mutateLocal(i: Int) returns Int\n\
  effects none\n\
do\n\
  var a = [1, 2, 3]\n\
  arraySet(edit a, 0, 99)\n\
  return arrayGet(a, i)\n\
end\n\
function mutateViaEditCall(i: Int) returns Int\n\
  effects none\n\
do\n\
  var a = [1, 2, 3]\n\
  bumpFirst(edit a)\n\
  return arrayGet(a, i)\n\
end\n\
function readOriginal(i: Int) returns Int\n\
  effects none\n\
do\n\
  let a = [1, 2, 3]\n\
  return arrayGet(a, i)\n\
end\n\
function returnByVal() returns Array<Int, 3>\n\
  effects none\n\
do\n\
  return [1, 2, 3]\n\
end\n\
function mutateLarge(i: Int) returns Int\n\
  effects none\n\
do\n\
  var big = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160]\n\
  arraySet(edit big, 0, 999)\n\
  return arrayGet(big, i)\n\
end\n\
function readLarge(i: Int) returns Int\n\
  effects none\n\
do\n\
  let big = [10, 20, 30, 40, 50, 60, 70, 80, 90, 100, 110, 120, 130, 140, 150, 160]\n\
  return arrayGet(big, i)\n\
end\n";

#[test]
fn mutating_local_from_const_array_never_corrupts_rodata_and_deduplicates() {
    let module = check_sal(MUTATION_ISOLATION_SAL);
    let artifact = compile_module_wasm(&module).expect("compile mutation isolation module");
    let sections = parse_wasm_sections(&artifact.bytes);
    let data_len = sections.iter().find(|(id, _)| *id == 11).map(|(_, len)| *len).expect("Section 11 present");
    // Four uses of `[1, 2, 3]` (24 bytes) + two uses of 16-element `big` (128 bytes) -> 152 bytes deduplicated.
    assert!(data_len < 180, "expected deduplicated 152-byte tables in Section 11, got {data_len} bytes");
    if !node_available() {
        return;
    }
    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        true,
        "for (let k = 0; k < 5; k++) {\n\
           if (e.readOriginal(0n) !== 1n || e.readOriginal(1n) !== 2n || e.readOriginal(2n) !== 3n) throw new Error('pre readOriginal');\n\
           if (e.mutateLocal(0n) !== 99n || e.mutateLocal(1n) !== 2n || e.mutateLocal(2n) !== 3n) throw new Error('mutateLocal');\n\
           if (e.mutateViaEditCall(0n) !== 51n || e.mutateViaEditCall(1n) !== 2n) throw new Error('mutateViaEditCall');\n\
           if (e.readOriginal(0n) !== 1n || e.readOriginal(1n) !== 2n || e.readOriginal(2n) !== 3n) throw new Error('post readOriginal corrupted!');\n\
           if (e.mutateLarge(0n) !== 999n || e.mutateLarge(15n) !== 160n) throw new Error('mutateLarge');\n\
           if (e.readLarge(0n) !== 10n || e.readLarge(15n) !== 160n) throw new Error('readLarge corrupted!');\n\
           e.returnByVal(64);\n\
           const m = new BigInt64Array(e.memory.buffer);\n\
           if (m[8] !== 1n || m[9] !== 2n || m[10] !== 3n) throw new Error('returnByVal mismatch');\n\
           m[8] = 777n;\n\
           if (e.readOriginal(0n) !== 1n) throw new Error('sret mutation corrupted rodata!');\n\
         }\n\
         if (e.__sal_sp_get() !== 65536) throw new Error('$sp not 65536: ' + e.__sal_sp_get());",
    );
}

#[test]
fn const_32_element_lookup_table_shrinks_code_section_drastically() {
    let const_elems = (0..32).map(|k| format!("{} as Int32", k * 100_003 + 7)).collect::<Vec<_>>().join(", ");
    let dyn_elems = (0..32)
        .map(|k| if k == 0 { "seed".to_string() } else { format!("{} as Int32", k * 100_003 + 7) })
        .collect::<Vec<_>>()
        .join(", ");
    let const_src = format!(
        "function lut(i: Int) returns Int32\n  effects none\ndo\n  let t: Array<Int32, 32> = [{const_elems}]\n  return arrayGet(t, i)\nend\n"
    );
    let dyn_src = format!(
        "function lut(i: Int, seed: Int32) returns Int32\n  effects none\ndo\n  let t: Array<Int32, 32> = [{dyn_elems}]\n  return arrayGet(t, i)\nend\n"
    );
    let const_art = compile_module_wasm(&check_sal(&const_src)).expect("compile const 32-elem lut");
    let dyn_art = compile_module_wasm(&check_sal(&dyn_src)).expect("compile dynamic 32-elem lut");
    let const_secs = parse_wasm_sections(&const_art.bytes);
    let dyn_secs = parse_wasm_sections(&dyn_art.bytes);
    let const_code = const_secs.iter().find(|(id, _)| *id == 10).map(|(_, l)| *l).expect("const code sec");
    let dyn_code = dyn_secs.iter().find(|(id, _)| *id == 10).map(|(_, l)| *l).expect("dyn code sec");
    assert!(const_secs.iter().any(|(id, _)| *id == 11), "const lut must emit Section 11");
    assert!(!dyn_secs.iter().any(|(id, _)| *id == 11), "dynamic array must not emit Section 11");
    assert!(
        const_code * 2 < dyn_code,
        "expected const Code section ({const_code}B) to be < half of dynamic ({dyn_code}B)"
    );
    assert!(
        const_art.bytes.len() < dyn_art.bytes.len(),
        "expected total const wasm ({}B) smaller than dynamic ({}B)",
        const_art.bytes.len(),
        dyn_art.bytes.len(),
    );
    if node_available() {
        for idx in [0i64, 1, 15, 31] {
            let expected = idx * 100_003 + 7;
            assert_eq!(run_wasm_with_runtime(&const_art.bytes, "lut", &[idx]).expect("lut"), expected);
        }
    }
}

#[test]
fn secret_arrays_never_emit_rodata() {
    let src = "\
function secretTable(i: Int) returns Int\n\
  effects none\n\
do\n\
  let k: Secret<Array<UInt8, 4>> = secret([11 as UInt8, 22 as UInt8, 33 as UInt8, 44 as UInt8])\n\
  let _ = k\n\
  return i + 1\n\
end\n";
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile secret module");
    let ids: Vec<u8> = parse_wasm_sections(&artifact.bytes).into_iter().map(|(id, _)| id).collect();
    assert!(!ids.contains(&11), "Secret<T> module must never emit Section 11 rodata: {ids:?}");
}

#[test]
fn single_span_edit_and_sret_exports_cannot_overwrite_rodata() {
    let src = "\
function lookup(i: Int) returns Int32\n\
  effects none\n\
do\n\
  let tbl: Array<Int32, 4> = [111 as Int32, 222 as Int32, 333 as Int32, 444 as Int32]\n\
  return arrayGet(tbl, i)\n\
end\n\
function clobber(edit dst: Array<Int32, 4>) returns Unit\n\
  effects none\n\
do\n\
  arraySet(edit dst, 0, 999 as Int32)\n\
end\n\
function make() returns Array<Int32, 4>\n\
  effects none\n\
do\n\
  return [777 as Int32, 888 as Int32, 999 as Int32, 1000 as Int32]\n\
end\n";
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile rodata guard test");
    assert!(
        parse_wasm_sections(&artifact.bytes).iter().any(|(id, _)| *id == 11),
        "expected Section 11 rodata"
    );
    if !node_available() {
        return;
    }
    run_node_wasm(
        &artifact.bytes,
        "if (e.lookup(0n) !== 111) throw new Error('pre lookup(0)');\n\
         mustTrap('clobber(65536) into rodata', () => e.clobber(65536));\n\
         mustTrap('clobber(65524) straddling rodata', () => e.clobber(65524));\n\
         mustTrap('make(65536) sret into rodata', () => e.make(65536));\n\
         mustTrap('make(65524) sret straddling rodata', () => e.make(65524));\n\
         if (e.lookup(0n) !== 111 || e.lookup(3n) !== 444) throw new Error('rodata corrupted!');\n\
         e.make(64);\n\
         const view = new Int32Array(e.memory.buffer, 64, 4);\n\
         if (view[0] !== 777 || view[3] !== 1000) throw new Error('valid make(64) mismatch');\n\
         e.clobber(64);\n\
         if (view[0] !== 999) throw new Error('valid clobber(64) mismatch');\n\
         if (e.lookup(0n) !== 111) throw new Error('post valid calls lookup(0)');",
    );
}

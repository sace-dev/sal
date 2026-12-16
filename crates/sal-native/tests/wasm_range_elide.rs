mod common;

use common::{check_sal, node_available, run_node_wasm};
use sal_native::compile_module_wasm;
use std::collections::BTreeMap;

fn read_uleb32(bytes: &[u8], pos: &mut usize) -> u32 {
    let mut val = 0u32;
    let mut shift = 0u32;
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

fn skip_leb(bytes: &[u8], pos: &mut usize) {
    loop {
        let b = bytes[*pos];
        *pos += 1;
        if b & 0x80 == 0 {
            return;
        }
    }
}

fn decode_body_opcodes(body: &[u8]) -> Vec<u8> {
    let mut pos = 0usize;
    let local_groups = read_uleb32(body, &mut pos);
    for _ in 0..local_groups {
        let _count = read_uleb32(body, &mut pos);
        pos += 1; // ValType
    }
    let mut ops = Vec::new();
    while pos < body.len() {
        let op = body[pos];
        pos += 1;
        ops.push(op);
        match op {
            0x02..=0x04 | 0x3F..=0x40 => pos += 1,
            0x0C..=0x0D | 0x10 | 0x20..=0x24 => {
                let _ = read_uleb32(body, &mut pos);
            }
            0x0E => {
                let n = read_uleb32(body, &mut pos);
                for _ in 0..=n {
                    let _ = read_uleb32(body, &mut pos);
                }
            }
            0x11 | 0x28..=0x3E => {
                let _ = read_uleb32(body, &mut pos);
                let _ = read_uleb32(body, &mut pos);
            }
            0x41..=0x42 => skip_leb(body, &mut pos),
            0x43 => pos += 4,
            0x44 => pos += 8,
            _ => {}
        }
    }
    ops
}

fn exported_func_opcodes(wasm: &[u8]) -> BTreeMap<String, Vec<u8>> {
    assert_eq!(&wasm[..8], b"\0asm\x01\0\0\0", "invalid WASM header");
    let mut pos = 8usize;
    let mut import_fns = 0u32;
    let mut exports: Vec<(String, u32)> = Vec::new();
    let mut bodies: Vec<Vec<u8>> = Vec::new();

    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let len = read_uleb32(wasm, &mut pos) as usize;
        let sec = &wasm[pos..pos + len];
        pos += len;
        let mut p = 0usize;
        match id {
            2 => {
                let count = read_uleb32(sec, &mut p);
                for _ in 0..count {
                    let mlen = read_uleb32(sec, &mut p) as usize;
                    p += mlen;
                    let nlen = read_uleb32(sec, &mut p) as usize;
                    p += nlen;
                    let kind = sec[p];
                    p += 1;
                    if kind == 0x00 {
                        import_fns += 1;
                        let _ = read_uleb32(sec, &mut p);
                    }
                }
            }
            7 => {
                let count = read_uleb32(sec, &mut p);
                for _ in 0..count {
                    let nlen = read_uleb32(sec, &mut p) as usize;
                    let name = String::from_utf8(sec[p..p + nlen].to_vec()).expect("utf8 export");
                    p += nlen;
                    let kind = sec[p];
                    p += 1;
                    let idx = read_uleb32(sec, &mut p);
                    if kind == 0x00 {
                        exports.push((name, idx));
                    }
                }
            }
            10 => {
                let count = read_uleb32(sec, &mut p);
                for _ in 0..count {
                    let blen = read_uleb32(sec, &mut p) as usize;
                    bodies.push(decode_body_opcodes(&sec[p..p + blen]));
                    p += blen;
                }
            }
            _ => {}
        }
    }

    let mut out = BTreeMap::new();
    for (name, idx) in exports {
        if let Some(def_idx) = idx.checked_sub(import_fns)
            && let Some(ops) = bodies.get(def_idx as usize)
        {
            out.insert(name, ops.clone());
        }
    }
    out
}

#[test]
fn provably_in_bounds_int32_elides_overflow_checks_and_unbounded_still_traps() {
    let src = r#"
function maskScale(x: Int32) returns Int32
  effects none
do
  return ((x & 255) * 3) + 5
end

function packBytes(b: UInt8, c: UInt8) returns Int32
  effects none
do
  return (b as Int32) * 16 + (c as Int32)
end

function signedNarrow(a: Int8, b: Int16) returns Int32
  effects none
do
  return (a as Int32) * 4 - (b as Int32)
end

function shiftedScale(x: Int32) returns Int32
  effects none
do
  return ((x >> 16) * 2) - 1
end

function unboundedAdd(a: Int32, b: Int32) returns Int32
  effects none
do
  return a + b
end

function unboundedSub(a: Int32, b: Int32) returns Int32
  effects none
do
  return a - b
end

function unboundedMul(a: Int32, b: Int32) returns Int32
  effects none
do
  return a * b
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile wasm");
    let ops = exported_func_opcodes(&artifact.bytes);

    // Zero `unreachable` (0x00) traps, with raw `i32.mul` (0x6C) and `i32.add` (0x6A) / `i32.sub` (0x6B).
    for name in ["maskScale", "packBytes"] {
        let body = &ops[name];
        assert!(!body.contains(&0x00), "{name} should have zero unreachable traps: {body:02x?}");
        assert!(body.contains(&0x6C), "{name} should emit raw i32.mul: {body:02x?}");
        assert!(body.contains(&0x6A), "{name} should emit raw i32.add: {body:02x?}");
    }
    let narrow = &ops["signedNarrow"];
    assert!(!narrow.contains(&0x00), "signedNarrow should have zero unreachable traps: {narrow:02x?}");
    assert!(narrow.contains(&0x6C), "signedNarrow should emit raw i32.mul: {narrow:02x?}");
    assert!(narrow.contains(&0x6B), "signedNarrow should emit raw i32.sub: {narrow:02x?}");

    let shifted = &ops["shiftedScale"];
    assert!(shifted.contains(&0x6C), "shiftedScale should emit raw i32.mul: {shifted:02x?}");
    assert!(shifted.contains(&0x6B), "shiftedScale should emit raw i32.sub: {shifted:02x?}");

    // Unbounded arithmetic must NOT emit raw i32.add/sub/mul; it stays on the checked path.
    for (name, raw_op) in [("unboundedAdd", 0x6A), ("unboundedSub", 0x6B), ("unboundedMul", 0x6C)] {
        let body = &ops[name];
        assert!(!body.contains(&raw_op), "{name} must not emit raw opcode 0x{raw_op:02x}: {body:02x?}");
        assert!(
            body.contains(&0x00) || body.contains(&0x10),
            "{name} must keep checked overflow trap/helper: {body:02x?}"
        );
    }

    if node_available() {
        run_node_wasm(
            &artifact.bytes,
            "if (e.maskScale(0) !== 5) throw new Error('maskScale(0)');\n\
             if (e.maskScale(255) !== 770) throw new Error('maskScale(255)');\n\
             if (e.maskScale(-1) !== 770) throw new Error('maskScale(-1)');\n\
             if (e.maskScale(-2147483648) !== 5) throw new Error('maskScale(MIN)');\n\
             if (e.packBytes(0, 0) !== 0) throw new Error('packBytes(0,0)');\n\
             if (e.packBytes(255, 255) !== 4335) throw new Error('packBytes(255,255)');\n\
             if (e.packBytes(10, 7) !== 167) throw new Error('packBytes(10,7)');\n\
             if (e.signedNarrow(-128, -32768) !== 32256) throw new Error('signedNarrow min');\n\
             if (e.signedNarrow(127, 32767) !== -32259) throw new Error('signedNarrow max');\n\
             if (e.shiftedScale(-2147483648) !== -65537) throw new Error('shiftedScale MIN');\n\
             if (e.shiftedScale(2147483647) !== 65533) throw new Error('shiftedScale MAX');\n\
             if (e.unboundedAdd(2147483646, 1) !== 2147483647) throw new Error('unboundedAdd ok');\n\
             mustTrap('unboundedAdd max+1', () => e.unboundedAdd(2147483647, 1));\n\
             mustTrap('unboundedSub min-1', () => e.unboundedSub(-2147483648, 1));\n\
             mustTrap('unboundedMul min*-1', () => e.unboundedMul(-2147483648, -1));",
        );
    }
}

#[test]
fn negative_mask_keeps_overflow_trap() {
    let src = r#"
function negMaskAdd(x: Int32) returns Int32
  effects none
do
  return (x & -1) + 1
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile wasm");
    let ops = exported_func_opcodes(&artifact.bytes);
    let body = &ops["negMaskAdd"];
    assert!(!body.contains(&0x6A), "negMaskAdd must not emit raw i32.add: {body:02x?}");
    assert!(
        body.contains(&0x00) || body.contains(&0x10),
        "negMaskAdd must keep checked overflow trap/helper: {body:02x?}"
    );

    if node_available() {
        run_node_wasm(
            &artifact.bytes,
            "if (e.negMaskAdd(41) !== 42) throw new Error('negMaskAdd(41)');\n\
             mustTrap('negMaskAdd max+1', () => e.negMaskAdd(2147483647));",
        );
    }
}

#[test]
fn non_canonical_bool_param_is_canonicalized_before_elided_add() {
    let src = r#"
function f(flag: Bool) returns Int32
  effects none
do
  let bit: Int32 = match flag
    case true
      1 as Int32
    case false
      0 as Int32
  end
  return bit + 2147483646
end

function eqTrue(flag: Bool) returns Bool
  effects none
do
  return flag == true
end

function idBool(flag: Bool) returns Bool
  effects none
do
  return flag
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile wasm");
    let ops = exported_func_opcodes(&artifact.bytes);
    // Every by-value Bool parameter must be canonicalized via
    // `local.get; i64.const 0; i64.ne (0x52); i64.extend_i32_u (0xAD); local.set`.
    for name in ["f", "eqTrue", "idBool"] {
        let body = &ops[name];
        assert!(
            body.windows(5).any(|w| w == [0x20, 0x42, 0x52, 0xAD, 0x21]),
            "{name} missing Bool canonicalization prologue: {body:02x?}"
        );
    }
    if node_available() {
        run_node_wasm(
            &artifact.bytes,
            "if (e.f(0n) !== 2147483646) throw new Error('f(0n)');\n\
             if (e.f(1n) !== 2147483647) throw new Error('f(1n)');\n\
             if (e.f(2n) !== 2147483647) throw new Error('f(2n) got ' + e.f(2n));\n\
             if (e.f(-1n) !== 2147483647) throw new Error('f(-1n) got ' + e.f(-1n));\n\
             if (e.eqTrue(0n) !== 0n || e.eqTrue(1n) !== 1n || e.eqTrue(2n) !== 1n || e.eqTrue(-1n) !== 1n) throw new Error('eqTrue');\n\
             if (e.idBool(0n) !== 0n || e.idBool(1n) !== 1n || e.idBool(2n) !== 1n || e.idBool(-1n) !== 1n) throw new Error('idBool');",
        );
    }
}

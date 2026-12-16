//! Tests for WASM constant shift / rotate count elision (`wasm/bits.rs`):
//! - In-range compile-time literal shift / rotate counts emit `i32.const` / `i64.const`
//!   directly with no runtime `store_checked_count` trap branch.
//! - Bytecode shrinks substantially compared to dynamic shift counts.
//! - Dynamic counts and out-of-range runtime counts still trap cleanly.

mod common;

use common::{check_sal, lock_and_reset, node_available};
use sal_native::compile_module_wasm;
use sal_native::wasm::{WasmError, run_wasm_with_runtime};

fn read_uleb(bytes: &[u8], pos: &mut usize) -> usize {
    let (mut val, mut shift) = (0usize, 0u32);
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= usize::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

/// Extracts the raw Section 10 (Code) body of defined function `index` (locals + instructions).
fn code_body(wasm: &[u8], index: usize) -> Vec<u8> {
    assert_eq!(&wasm[..8], b"\0asm\x01\0\0\0");
    let mut pos = 8;
    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let len = read_uleb(wasm, &mut pos);
        if id == 10 {
            let count = read_uleb(wasm, &mut pos);
            assert!(index < count, "code section has {count} bodies, wanted {index}");
            for i in 0..count {
                let body_len = read_uleb(wasm, &mut pos);
                let body = &wasm[pos..pos + body_len];
                pos += body_len;
                if i == index {
                    return body.to_vec();
                }
            }
        }
        pos += len;
    }
    panic!("WASM module missing Section 10 (Code)");
}

const SHIFT_SUITE: &str = "\
function shlZeroI32(x: Int32) returns Int32
  return x << 0
end
function shrArithI32(x: Int32) returns Int32
  return x >> 8
end
function shrLogicU32(x: UInt32) returns Int
  return (x >> 28) as Int
end
function shlCastI64(x: Int64) returns Int64
  return x << (5 as UInt32)
end
function shlNarrowI8(x: Int8) returns Int
  return (x << 1) as Int
end
function shlNarrowU8(x: UInt8) returns Int
  return (x << 4) as Int
end
function shrNarrowI16(x: Int16) returns Int
  return (x >> 15) as Int
end
function shrNarrowU16(x: UInt16) returns Int
  return (x >> 15) as Int
end
function rotZeroU8(x: UInt8) returns Int
  return rotateLeft(x, 0) as Int
end
function rotRightZeroI8(x: Int8) returns Int
  return rotateRight(x, 0) as Int
end
function rotLeftU8(x: UInt8) returns Int
  return rotateLeft(x, 3) as Int
end
function rotRightI16(x: Int16) returns Int
  return rotateRight(x, 1) as Int
end
function rotLeftU32(x: UInt32) returns Int
  return rotateLeft(x, 4) as Int
end
function rotRightI64(x: Int64) returns Int64
  return rotateRight(x, 1)
end
function dynShiftI32(x: Int32, n: Int32) returns Int32
  return x << n
end
function dynRotU32(x: UInt32, n: UInt32) returns Int
  return rotateLeft(x, n) as Int
end
function dynRotI32(x: Int32, n: Int32) returns Int32
  return rotateRight(x, n)
end
function trapOobShlI32(x: Int32) returns Int32
  let n: Int32 = 32
  return x << n
end
function trapOobShrNegI64(x: Int64) returns Int64
  let n: Int64 = -1
  return x >> n
end
function trapOobShlU8(x: UInt8) returns Int
  let n: UInt8 = 8
  return (x << n) as Int
end
function trapOobRotI32(x: Int32) returns Int32
  let n: Int32 = 32
  return rotateLeft(x, n)
end
function trapOobRotNeg(x: Int64) returns Int64
  let n: Int64 = -1
  return rotateRight(x, n)
end
";

#[test]
fn constant_shift_elision_shrinks_bytecode_and_removes_trap_branch() {
    let const_src = "\
function shiftConst(x: Int32) returns Int32
  let a = (x >> 1) | (x << 2)
  let b = (a >> 3) ^ (a << 4)
  let c = (b >> 5) | (b << 6)
  let d = (c >> 7) ^ (c << 8)
  return d
end
";
    let dyn_src = "\
function shiftDyn(x: Int32, s1: Int32, s2: Int32, s3: Int32, s4: Int32) returns Int32
  let a = (x >> s1) | (x << s2)
  let b = (a >> s3) ^ (a << s4)
  let c = (b >> s1) | (b << s2)
  let d = (c >> s3) ^ (c << s4)
  return d
end
";
    let const_wasm = compile_module_wasm(&check_sal(const_src)).expect("compile const shifts");
    let dyn_wasm = compile_module_wasm(&check_sal(dyn_src)).expect("compile dynamic shifts");

    let const_body = code_body(&const_wasm.bytes, 0);
    let dyn_body = code_body(&dyn_wasm.bytes, 0);

    // 8 constant shifts save >= 120 bytes vs 8 dynamic checked shifts (15 bytes saved per shift).
    assert!(
        const_body.len() + 120 <= dyn_body.len(),
        "expected constant shift elision to save >=120 bytes (const={} B, dyn={} B)",
        const_body.len(),
        dyn_body.len(),
    );

    // Single shift/rotate body must contain zero `if` (0x04) / `unreachable` (0x00) trap branches.
    let single_src = "\
function oneShift(x: Int32) returns Int32
  return x >> 8
end
function oneRot(x: UInt32) returns UInt32
  return rotateLeft(x, 7)
end
function oneCastShift(x: Int64) returns Int64
  return x << (12 as UInt32)
end
";
    let single_wasm = compile_module_wasm(&check_sal(single_src)).expect("compile single shifts");
    let expected_seq: &[(usize, &str, &[u8])] = &[
        // local.get 0; i64.const 12; i64.shl
        (0, "oneCastShift", &[0x20, 0x00, 0x42, 0x0C, 0x86]),
        // local.get 0; i32.const 7; i32.rotl
        (1, "oneRot", &[0x20, 0x00, 0x41, 0x07, 0x77]),
        // local.get 0; i32.const 8; i32.shr_s
        (2, "oneShift", &[0x20, 0x00, 0x41, 0x08, 0x75]),
    ];
    for &(idx, name, seq) in expected_seq {
        let body = code_body(&single_wasm.bytes, idx);
        let mut p = 0;
        let decl_groups = read_uleb(&body, &mut p);
        for _ in 0..decl_groups {
            let _n = read_uleb(&body, &mut p);
            p += 1;
        }
        let instrs = &body[p..];
        assert!(
            instrs.windows(seq.len()).any(|w| w == seq),
            "{name} missing direct shift/rotate sequence {seq:02x?} in {instrs:02x?}",
        );
        assert!(
            !instrs.windows(2).any(|w| w == [0x04, 0x40]),
            "{name} should have no `if void` trap branch, got {instrs:02x?}",
        );
    }
}

#[test]
fn constant_and_dynamic_shifts_execute_and_trap_correctly() {
    if !node_available() {
        eprintln!("skipping WASM execution: node is unavailable");
        return;
    }
    let _guard = lock_and_reset();

    let wasm = compile_module_wasm(&check_sal(SHIFT_SUITE)).expect("compile shift suite");

    let cases: &[(&str, &[i64], i64)] = &[
        ("shlZeroI32", &[12345], 12345),
        ("shrArithI32", &[-256], -1),
        ("shrLogicU32", &[i64::from(0xF000_0000_u32.cast_signed())], 15),
        ("shlCastI64", &[3], 96),
        ("shlNarrowI8", &[0x40], -128),
        ("shlNarrowU8", &[0xAB], 0xB0),
        ("shrNarrowI16", &[-32768], -1),
        ("shrNarrowU16", &[0x8000], 1),
        ("rotZeroU8", &[0xAB], 0xAB),
        ("rotRightZeroI8", &[-85], -85),
        ("rotLeftU8", &[0b1010_0001], 0b0000_1101),
        ("rotRightI16", &[1], -32768),
        ("rotLeftU32", &[i64::from(0x8000_0001_u32.cast_signed())], 0x18),
        ("rotRightI64", &[1], i64::MIN),
        ("dynShiftI32", &[1, 31], i64::from(i32::MIN)),
        ("dynRotU32", &[1, 4], 16),
        ("dynRotI32", &[16, 4], 1),
    ];
    for &(name, args, expected) in cases {
        let got = run_wasm_with_runtime(&wasm.bytes, name, args)
            .unwrap_or_else(|e| panic!("WASM `{name}`({args:?}) failed: {e}"));
        assert_eq!(got, expected, "WASM `{name}`({args:?})");
    }

    let traps: &[(&str, &[i64])] = &[
        ("dynShiftI32", &[1, 32]),
        ("dynShiftI32", &[1, -1]),
        ("dynRotU32", &[1, 32]),
        ("dynRotI32", &[1, -1]),
        ("trapOobShlI32", &[1]),
        ("trapOobShrNegI64", &[1]),
        ("trapOobShlU8", &[1]),
        ("trapOobRotI32", &[1]),
        ("trapOobRotNeg", &[1]),
    ];
    for &(name, args) in traps {
        let res = run_wasm_with_runtime(&wasm.bytes, name, args);
        assert!(
            matches!(res, Err(WasmError::Trap { .. })),
            "expected WASM trap for `{name}`({args:?}), got {res:?}",
        );
    }
}

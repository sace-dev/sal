//! Permanent zero-alloc regression guard for the WebAssembly 1.0 backend: pure integer, record,
//! array, slice, `rodata` LUT and checked `Int32` modules must compile with no heap runtime at
//! all. The emitted binary is parsed section by section (Import 2, Function 3, Memory 5, Global 6,
//! Export 7) and pinned to zero heap globals, zero heap helper imports / functions / exports, the
//! single shadow-stack memory, and an explicit byte budget; the `.wasm.mjs` loader is pinned to
//! carry no UTF-8 `String` / `Bytes` marshaling boilerplate.

mod common;

use common::{check_sal, node_available, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;

/// Shadow-stack frame helpers every module carries (`__sal_sp_get` / `__sal_sp_set` and friends).
const FRAME_HELPERS: usize = 6;

/// The two mutable shadow-stack globals: `$sp` and `$top` (outermost live frame).
const STACK_GLOBALS: usize = 2;

const INT_SAL: &str = "\
function addInt(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a + b\nend\n\
function poly(x: Int) returns Int\n  effects none\ndo\n  return (x * x + 3 * x - 7) / 2\nend\n";

const RECORD_SAL: &str = "\
record Pt\n  x: Int\n  y: Int\nend\n\
function makePt(x: Int, y: Int) returns Pt\n  effects none\ndo\n  return Pt(x: x, y: y)\nend\n\
function manhattan(x: Int, y: Int) returns Int\n  effects none\ndo\n  let p = makePt(x, y)\n  return p.x + p.y\nend\n";

const ARRAY_SAL: &str = "\
function sumArr(a: Int) returns Int\n  effects none\ndo\n\
  var arr: Array<Int, 4> = [a, a + 1, a + 2, a + 3]\n  arraySet(edit arr, 0, 10)\n\
  return arrayGet(arr, 0) + arrayGet(arr, 1) + arrayGet(arr, 2) + arrayGet(arr, 3)\nend\n";

const SLICE_SAL: &str = "\
record P\n  a: Int32\nend\n\
function firstA(s: Slice<P>) returns Int32\n  effects none\ndo\n  return sliceGet(s, 0).a\nend\n\
function count(s: Slice<P>) returns Int\n  effects none\ndo\n  return sliceLength(s)\nend\n";

const RODATA_SAL: &str = "\
function lutI32(i: Int) returns Int32\n  effects none\ndo\n\
  let tbl: Array<Int32, 5> = [14180406 as Int32, -2147483648 as Int32, 0 as Int32, 42 as Int32, 2147483647 as Int32]\n\
  return arrayGet(tbl, i)\nend\n";

const CHECKED_I32_SAL: &str = "\
function addI32(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n  return a + b\nend\n\
function mixI32(a: Int32, b: Int32, c: Int32) returns Int32\n  effects none\ndo\n  return (a + b) * c - a\nend\n";

/// `(label, source, SAL functions, extra internal helpers, .wasm byte budget, .wasm.mjs byte
/// budget)`. Internal helpers are hostile-view entry wrappers (`slice`) and lazily emitted
/// checked-`Int32` helpers (`add` / `sub` / `mul`). Budgets are the 2026-12-16 sizes (int 544,
/// record 407, array 715, slice 760, rodata 342, checked 427 bytes; loaders 1589..3196 bytes)
/// plus ~12% headroom: a heap runtime leaking into these modules blows straight through them.
const CASES: &[(&str, &str, usize, usize, usize, usize)] = &[
    ("int", INT_SAL, 2, 0, 608, 1900),
    ("record", RECORD_SAL, 2, 0, 464, 3600),
    ("array", ARRAY_SAL, 1, 0, 800, 1780),
    ("slice", SLICE_SAL, 2, 2, 848, 3330),
    ("rodata", RODATA_SAL, 1, 0, 384, 1920),
    ("checked_i32", CHECKED_I32_SAL, 2, 3, 480, 1950),
];

/// Loader identifiers that only exist once a module marshals UTF-8 `String` / `Bytes`.
const HEAP_JS_MARKERS: &[&str] = &[
    "TextDecoder", "TextEncoder", "readString", "writeString", "readBytes", "writeBytes",
    "__sal_js_str", "__sal_js_bytes", "marshal",
];

fn read_uleb(bytes: &[u8], pos: &mut usize) -> u32 {
    let (mut out, mut shift) = (0u32, 0u32);
    loop {
        let b = bytes[*pos];
        *pos += 1;
        out |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return out;
        }
        shift += 7;
    }
}

/// What a WebAssembly 1.0 binary declares, read straight from its sections.
#[derive(Debug, Default)]
struct WasmShape {
    imports: Vec<String>,
    functions: usize,
    /// `(flags, min, max)` per memory.
    memories: Vec<(u8, u32, Option<u32>)>,
    globals: usize,
    exports: Vec<String>,
    data_segments: usize,
}

fn name_at(bytes: &[u8], p: &mut usize) -> String {
    let n = read_uleb(bytes, p) as usize;
    let s = String::from_utf8_lossy(&bytes[*p..*p + n]).into_owned();
    *p += n;
    s
}

fn parse_shape(bytes: &[u8]) -> WasmShape {
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0", "invalid WASM 1.0 header");
    let mut shape = WasmShape::default();
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb(bytes, &mut pos) as usize;
        let end = pos + len;
        let mut p = pos;
        match id {
            2 => {
                for _ in 0..read_uleb(bytes, &mut p) {
                    let (m, n) = (name_at(bytes, &mut p), name_at(bytes, &mut p));
                    assert_eq!(bytes[p], 0x00, "non-function import {m}.{n}");
                    p += 1;
                    let _ = read_uleb(bytes, &mut p);
                    shape.imports.push(format!("{m}.{n}"));
                }
            }
            3 => shape.functions = read_uleb(bytes, &mut p) as usize,
            5 => {
                for _ in 0..read_uleb(bytes, &mut p) {
                    let flags = bytes[p];
                    p += 1;
                    let min = read_uleb(bytes, &mut p);
                    let max = (flags & 1 == 1).then(|| read_uleb(bytes, &mut p));
                    shape.memories.push((flags, min, max));
                }
            }
            6 => shape.globals = read_uleb(bytes, &mut p) as usize,
            7 => {
                for _ in 0..read_uleb(bytes, &mut p) {
                    shape.exports.push(name_at(bytes, &mut p));
                    p += 1;
                    let _ = read_uleb(bytes, &mut p);
                }
            }
            11 => shape.data_segments = read_uleb(bytes, &mut p) as usize,
            _ => {}
        }
        pos = end;
    }
    assert_eq!(pos, bytes.len(), "trailing bytes after the last section");
    shape
}

#[test]
fn zero_alloc_modules_carry_no_heap_runtime() {
    for &(label, src, sal_fns, internal, budget, js_budget) in CASES {
        let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("{label}: {e}"));
        let shape = parse_shape(&art.bytes);
        eprintln!("{label}: {} bytes, loader {} bytes, {shape:?}", art.bytes.len(), art.js_loader.len());
        assert!(shape.imports.is_empty(), "{label}: zero-alloc module imports {:?}", shape.imports);
        assert_eq!(shape.globals, STACK_GLOBALS, "{label}: heap globals appeared");
        assert_eq!(shape.functions, sal_fns + FRAME_HELPERS + internal, "{label}: function count");
        assert_eq!(shape.memories.len(), 1, "{label}: exactly one linear memory");
        let heap_exports: Vec<&String> = shape
            .exports
            .iter()
            .filter(|n| n.contains("heap") || n.contains("alloc") || n.starts_with("__sal_js_"))
            .collect();
        assert!(heap_exports.is_empty(), "{label}: heap helper exports {heap_exports:?}");
        // `memory`, the SAL functions, `__sal_sp_get` and `__sal_sp_set`: nothing else.
        assert_eq!(shape.exports.len(), 1 + sal_fns + 2, "{label}: exports {:?}", shape.exports);
        assert!(art.bytes.len() <= budget, "{label}: {} bytes exceeds the {budget}-byte budget", art.bytes.len());
        assert!(art.js_loader.len() <= js_budget, "{label}: loader {} bytes exceeds {js_budget}", art.js_loader.len());
        for marker in HEAP_JS_MARKERS {
            assert!(!art.js_loader.contains(marker), "{label}: loader carries heap boilerplate `{marker}`");
        }
        assert!(!art.js_loader.contains("createDecimalHost"), "{label}: decimal host in a zero-alloc loader");
    }
}

#[test]
fn zero_alloc_memory_is_one_stack_page_plus_rodata() {
    for &(label, src, ..) in CASES {
        let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("{label}: {e}"));
        let shape = parse_shape(&art.bytes);
        let (_, min, max) = shape.memories[0];
        let want = if label == "rodata" { 2 } else { 1 };
        assert_eq!(min, want, "{label}: initial memory pages");
        assert_eq!(max, None, "{label}: memory must not declare a heap growth cap");
        assert_eq!(shape.data_segments, usize::from(label == "rodata"), "{label}: data segments");
    }
}

#[test]
fn zero_alloc_loader_still_runs_every_fixture() {
    if !node_available() {
        eprintln!("skipping zero-alloc loader run: node not found");
        return;
    }
    let checks: &[(&str, &str)] = &[
        (INT_SAL, "if (loaded.addInt(40n, 2n) !== 42n || loaded.poly(3n) !== 5n) throw new Error('int');"),
        (RECORD_SAL, "if (loaded.manhattan(3n, 4n) !== 7n) throw new Error('record');"),
        (ARRAY_SAL, "if (loaded.sumArr(1n) !== 19n) throw new Error('array');"),
        (RODATA_SAL, "if (loaded.lutI32(3n) !== 42) throw new Error('rodata');"),
        (CHECKED_I32_SAL, "if (loaded.mixI32(1, 2, 3) !== 8) throw new Error('i32');\n\
          let trapped = false; try { loaded.addI32(2147483647, 1); } catch (e) { trapped = e instanceof WebAssembly.RuntimeError; }\n\
          if (!trapped) throw new Error('i32 overflow must trap');"),
    ];
    for (src, script) in checks {
        let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("{e}"));
        run_node_wasm_with_loader(&art.bytes, &art.js_loader, false, script);
    }
}

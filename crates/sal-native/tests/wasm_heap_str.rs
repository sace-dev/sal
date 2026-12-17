//! Stage 1 Wave 2.1: `String`, `StrSlice`, UTF-8 `rodata` literals and the `__sal_js_str_*`
//! loader marshaling on the WebAssembly linear-memory heap, pinned value-for-value and
//! trap-for-trap against the Cranelift JIT (`common::wasm_parity`), plus leak accounting
//! (`$live_strings`) and the JS <-> WASM `String` round trip through `loaded.marshal`.

mod common;

use common::wasm_parity::{JitWasmPair, assert_jit_wasm_str_eq};
use common::{check_sal, encode_hex, lock_and_reset, node_available, run_node_stdin, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;
use sal_native::runtime::sal_rt_live_strings;

const LIT_SAL: &str = "\
function greet() returns String\n  effects none\ndo\n  return \"h\u{e9}llo \u{1f980} \u{4e16}\u{754c}\"\nend\n\
function ascii() returns String\n  effects none\ndo\n  return \"plain ascii text, longer than one word\"\nend\n\
function empty() returns String\n  effects none\ndo\n  return \"\"\nend\n\
function litLen() returns Int\n  effects none\ndo\n  return stringLength(\"h\u{e9}llo \u{1f980} \u{4e16}\u{754c}\")\nend\n\
function byteAt(i: Int) returns Int\n  effects none\ndo\n  return stringByteAt(\"a\u{e9}\u{1f980}\", i)\nend\n\
function loopLit(n: Int) returns Int\n  effects none\ndo\n  var acc = 0\n  var i = 0\n  while i < n\n\
    acc = acc + stringLength(\"same\")\n    i = i + 1\n  end\n  return acc\nend\n";

const OPS_SAL: &str = "\
function sliceAt(a: Int, b: Int) returns String\n  effects [alloc]\ndo\n  return stringSlice(\"a\u{e9}\u{1f980}z\", a, b)\nend\n\
function sliceLen(a: Int, b: Int) returns Int\n  effects [alloc]\ndo\n\
  let s = stringSlice(\"a\u{e9}\u{1f980}z\", a, b)\n  return stringLength(s)\nend\n\
function joined(n: Int) returns String\n  effects [alloc]\ndo\n  var acc = \"\"\n  var i = 0\n  while i < n\n\
    acc = stringConcat(acc, \"ab\u{1f980}\")\n    i = i + 1\n  end\n  return acc\nend\n\
function joinedLen(n: Int) returns Int\n  effects [alloc]\ndo\n  let s = joined(n)\n  return stringLength(s)\nend\n\
function chained() returns String\n  effects [alloc]\ndo\n\
  return stringConcat(stringConcat(\"\", \"x\"), stringConcat(\"\u{4e16}\", \"\"))\nend\n\
function eqCase(k: Int) returns Int\n  effects [alloc]\ndo\n\
  let a = stringConcat(\"he\", \"llo\")\n  var b = \"hello\"\n\
  if k == 1\n    b = \"hellp\"\n  end\n  if k == 2\n    b = \"hell\"\n  end\n  if k == 3\n    b = \"\"\n  end\n\
  if stringEquals(a, b)\n    return 1\n  end\n  return 0\nend\n\
function emptyEq() returns Int\n  effects [alloc]\ndo\n\
  if stringEquals(stringSlice(\"abc\", 1, 1), \"\")\n    return 1\n  end\n  return 0\nend\n";

const VIEW_SAL: &str = "\
function viewLen(a: Int, b: Int) returns Int\n  effects none\ndo\n\
  let text = \"a\u{e9}\u{1f980}z\"\n  let v = strSubSlice(asStrSlice(text), a, b)\n  return strSliceLength(v)\nend\n\
function viewByte(a: Int, i: Int) returns Int\n  effects none\ndo\n\
  let text = \"hello world\"\n  let v = strSubSlice(asStrSlice(text), a, 11)\n  return strSliceByteAt(v, i)\nend\n\
function viewNested(i: Int) returns Int\n  effects none\ndo\n\
  let text = \"0123456789\"\n  let v = strSubSlice(strSubSlice(asStrSlice(text), 2, 9), 3, 6)\n  return strSliceByteAt(v, i)\nend\n\
function viewEq(a: Int, b: Int) returns Int\n  effects none\ndo\n\
  let p = \"abcabc\"\n  let q = \"xxabcx\"\n\
  let x = strSubSlice(asStrSlice(p), 0, 3)\n  let y = strSubSlice(asStrSlice(q), a, b)\n\
  if strSliceEquals(x, y)\n    return 1\n  end\n  return 0\nend\n";

const CMP_SAL: &str = "\
function cmpStr(k: Int) returns Int\n  effects [alloc]\ndo\n  let a = stringConcat(\"ab\", \"c\")\n  var b = \"abc\"\n\
  if k == 1\n    b = \"abd\"\n  end\n  if k == 2\n    b = \"ab\"\n  end\n  if k == 3\n    b = \"\u{e9}\"\n  end\n\
  var r = 0\n  if a == b\n    r = r + 1\n  end\n  if a < b\n    r = r + 10\n  end\n  if b < a\n    r = r + 100\n  end\n  return r\nend\n\
function hashStr(k: Int) returns Int\n  effects [alloc]\ndo\n  var a = stringConcat(\"h\u{e9}\", \"llo\")\n\
  if k == 1\n    a = \"\"\n  end\n  return ((hash(a) ^ hash(\"txt\")) % (1000000007 as UInt64)) as Int\nend\n";

const MARSHAL_SAL: &str = "\
function shout(s: String) returns String\n  effects [alloc]\ndo\n  return stringConcat(s, \"!\")\nend\n\
function bytesOf(s: String) returns Int\n  effects none\ndo\n  return stringLength(s)\nend\n\
function cut(s: String, a: Int, b: Int) returns String\n  effects [alloc]\ndo\n  return stringSlice(s, a, b)\nend\n";

#[test]
fn literals_lengths_and_bytes_match_jit() {
    let pair = JitWasmPair::new(LIT_SAL);
    assert_eq!(pair.assert_str_eq("greet", &[]), "h\u{e9}llo \u{1f980} \u{4e16}\u{754c}");
    assert_eq!(pair.assert_str_eq("ascii", &[]), "plain ascii text, longer than one word");
    assert_eq!(pair.assert_str_eq("empty", &[]), "");
    assert_eq!(pair.assert_i64_eq("litLen", &[]), 18);
    let bytes: Vec<i64> = (0..7).map(|i| pair.assert_i64_eq("byteAt", &[i])).collect();
    assert_eq!(bytes, [0x61, 0xC3, 0xA9, 0xF0, 0x9F, 0xA6, 0x80]);
    for oob in [7, 8, -1, i64::MIN, i64::MAX] {
        pair.assert_trap("byteAt", &[oob]);
    }
    assert_eq!(pair.assert_i64_eq("loopLit", &[1000]), 4000);
}

#[test]
fn slice_concat_and_equality_match_jit() {
    let pair = JitWasmPair::new(OPS_SAL);
    // "a" = 0..1, "é" = 1..3, "🦀" = 3..7, "z" = 7..8.
    for (a, b, want) in [(0, 8, "a\u{e9}\u{1f980}z"), (1, 3, "\u{e9}"), (3, 7, "\u{1f980}"), (8, 8, ""), (0, 0, ""), (7, 8, "z")] {
        assert_eq!(pair.assert_str_eq("sliceAt", &[a, b]), want, "sliceAt({a}, {b})");
    }
    for (a, b) in [(-1, 2), (2, 1), (0, 9), (2, 3), (1, 2), (4, 7), (3, 5), (i64::MIN, 0), (0, i64::MAX)] {
        pair.assert_trap("sliceLen", &[a, b]);
    }
    assert_eq!(pair.assert_i64_eq("sliceLen", &[1, 7]), 6);
    assert_eq!(pair.assert_str_eq("joined", &[0]), "");
    assert_eq!(pair.assert_str_eq("joined", &[3]), "ab\u{1f980}ab\u{1f980}ab\u{1f980}");
    assert_eq!(pair.assert_i64_eq("joinedLen", &[2000]), 12_000);
    assert_eq!(pair.assert_str_eq("chained", &[]), "x\u{4e16}");
    let eqs: Vec<i64> = (0..4).map(|k| pair.assert_i64_eq("eqCase", &[k])).collect();
    assert_eq!(eqs, [1, 0, 0, 0]);
    assert_eq!(pair.assert_i64_eq("emptyEq", &[]), 1);
}

#[test]
fn str_slice_views_match_jit() {
    let pair = JitWasmPair::new(VIEW_SAL);
    for (a, b, want) in [(0, 8, 8), (1, 3, 2), (3, 7, 4), (8, 8, 0), (2, 5, 3)] {
        assert_eq!(pair.assert_i64_eq("viewLen", &[a, b]), want, "viewLen({a}, {b})");
    }
    for (a, b) in [(-1, 2), (3, 2), (0, 9), (i64::MIN, 0)] {
        pair.assert_trap("viewLen", &[a, b]);
    }
    assert_eq!(pair.assert_i64_eq("viewByte", &[6, 0]), i64::from(b'w'));
    assert_eq!(pair.assert_i64_eq("viewByte", &[6, 4]), i64::from(b'd'));
    for (a, i) in [(6, 5), (6, -1), (11, 0), (12, 0)] {
        pair.assert_trap("viewByte", &[a, i]);
    }
    let nested: Vec<i64> = (0..3).map(|i| pair.assert_i64_eq("viewNested", &[i])).collect();
    assert_eq!(nested, [i64::from(b'5'), i64::from(b'6'), i64::from(b'7')]);
    pair.assert_trap("viewNested", &[3]);
    assert_eq!(pair.assert_i64_eq("viewEq", &[2, 5]), 1);
    assert_eq!(pair.assert_i64_eq("viewEq", &[1, 4]), 0);
    assert_eq!(pair.assert_i64_eq("viewEq", &[2, 4]), 0);
}

#[test]
fn string_comparisons_and_hashing_match_jit() {
    // `==` / `<` on `String` lower to `stringEquals` / `stringLength` / `stringByteAt` walks.
    let pair = JitWasmPair::new(CMP_SAL);
    let cmp: Vec<i64> = (0..4).map(|k| pair.assert_i64_eq("cmpStr", &[k])).collect();
    assert_eq!(cmp, [1, 10, 100, 10]);
    for k in 0..2 {
        pair.assert_i64_eq("hashStr", &[k]);
    }
}

/// `$live_strings` of a fresh WASM instance after `fn_name(args)` (raw export call), or `None`
/// without Node.js.
fn wasm_live_strings(src: &str, fn_name: &str, args: &[i64]) -> Option<i64> {
    if !node_available() {
        return None;
    }
    let art = compile_module_wasm(&check_sal(src)).unwrap_or_else(|e| panic!("WASM: {e}"));
    assert!(art.bytes.windows(21).any(|w| w == b"__sal_rt_live_strings"), "live-string counter export missing");
    let call_args = args.iter().map(|a| format!("{a}n")).collect::<Vec<_>>().join(", ");
    let js = format!(
        "const fs = require('fs');\n\
         const bytes = Uint8Array.from(Buffer.from(fs.readFileSync(0, 'utf8').trim(), 'hex'));\n\
         WebAssembly.instantiate(bytes, {{}}).then(({{ instance }}) => {{\n\
           const e = instance.exports;\n\
           e[{fn_name:?}]({call_args});\n\
           console.log('LIVE ' + e.__sal_rt_live_strings());\n\
         }}).catch((err) => {{ console.error(err); process.exit(1); }});\n"
    );
    let out = run_node_stdin(&js, &encode_hex(&art.bytes), "WASM live strings");
    let line = out.lines().find_map(|l| l.strip_prefix("LIVE ")).unwrap_or_else(|| panic!("no LIVE line: {out}"));
    Some(line.trim().parse().unwrap_or_else(|e| panic!("bad LIVE {line}: {e}")))
}

/// `$live_strings` after `fn_name(args)` on the JIT (interned literals included).
fn jit_live_strings(src: &str, fn_name: &str, args: &[i64]) -> i64 {
    let pair = JitWasmPair::new(src);
    let _guard = lock_and_reset();
    pair.jit.call_i64(fn_name, args).unwrap_or_else(|e| panic!("JIT {fn_name}{args:?}: {e}"));
    sal_rt_live_strings()
}

#[test]
fn scope_exit_releases_keep_live_strings_at_jit_level() {
    // Same release points as the native scope-exit pass: WASM keeps exactly what the JIT keeps.
    for (src, name, args) in [
        (OPS_SAL, "joinedLen", vec![50]),
        (OPS_SAL, "sliceLen", vec![1, 7]),
        (OPS_SAL, "eqCase", vec![1]),
        (OPS_SAL, "emptyEq", vec![]),
        (LIT_SAL, "loopLit", vec![100]),
        (VIEW_SAL, "viewEq", vec![2, 5]),
    ] {
        let jit = jit_live_strings(src, name, &args);
        eprintln!("{name}{args:?}: JIT keeps {jit} live strings");
        if let Some(wasm) = wasm_live_strings(src, name, &args) {
            assert_eq!(wasm, jit, "live strings after {name}{args:?}");
        }
    }
    assert_eq!(jit_live_strings(LIT_SAL, "loopLit", &[100]), 1, "a literal is interned once");
}

#[test]
fn js_string_round_trip_through_loader() {
    if !node_available() {
        eprintln!("skipping JS String round trip: node not found");
        return;
    }
    let art = compile_module_wasm(&check_sal(MARSHAL_SAL)).unwrap_or_else(|e| panic!("WASM: {e}"));
    for name in ["__sal_js_str_new", "__sal_js_str_ptr", "__sal_js_str_len", "__sal_js_str_drop"] {
        assert!(art.bytes.windows(name.len()).any(|w| w == name.as_bytes()), "missing export {name}");
    }
    run_node_wasm_with_loader(
        &art.bytes,
        &art.js_loader,
        false,
        "const x = loaded.exports;\n\
         const eq = (a, b) => { if (a !== b) throw new Error(JSON.stringify(a) + ' !== ' + JSON.stringify(b)); };\n\
         eq(x.shout('h\\u00e9 \\u{1f980}'), 'h\\u00e9 \\u{1f980}!');\n\
         eq(x.shout(''), '!');\n\
         eq(x.bytesOf('\\u4e16\\u754c'), 6n);\n\
         eq(x.cut('a\\u00e9\\u{1f980}z', 3n, 7n), '\\u{1f980}');\n\
         mustTrap('cut inside a code point', () => x.cut('a\\u00e9', 0n, 2n));\n\
         eq(x.cut('abc', 1n, 3n), 'bc');\n\
         const big = 'xy\\u{1f980}'.repeat(5000);\n\
         eq(x.shout(big), big + '!');\n\
         let threw = false;\n\
         try { x.shout('\\ud800'); } catch (err) { threw = err instanceof TypeError; }\n\
         if (!threw) throw new Error('lone surrogate must be rejected');\n\
         const h = loaded.marshal.writeString('round \\u{1f980} trip');\n\
         eq(loaded.marshal.readString(h), 'round \\u{1f980} trip');\n\
         for (let i = 0; i < 2000; i++) eq(x.shout('k' + i), 'k' + i + '!');\n",
    );
    assert_eq!(assert_jit_wasm_str_eq(OPS_SAL, "chained", &[]), "x\u{4e16}");
}

#[test]
fn heap_free_modules_still_get_no_string_runtime() {
    let art = compile_module_wasm(&check_sal("function f(a: Int) returns Int\n  effects none\ndo\n  return a + 1\nend\n"))
        .unwrap_or_else(|e| panic!("WASM: {e}"));
    for marker in ["__sal_rt_live_strings", "__sal_js_str_new", "__sal_str_alloc"] {
        assert!(!art.bytes.windows(marker.len()).any(|w| w == marker.as_bytes()), "{marker} leaked into a heap-free module");
    }
    assert!(!art.js_loader.contains("writeString"));
}

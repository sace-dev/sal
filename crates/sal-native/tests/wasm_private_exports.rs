//! Verifies that `private function` declarations are kept internal in the WebAssembly backend:
//! zero Section 7 export entries, zero `.wasm.mjs` bridge wrappers, and zero ABI entry guard
//! wrappers (even when taking `edit` / aggregate / `Slice` parameters), while still callable
//! directly from public functions in the same module.

mod common;

use common::{check_sal, node_available, run_node_wasm_with_loader};
use sal_native::wasm::{compile_module_wasm_for_entries, run_wasm_with_runtime};
use sal_native::compile_module_wasm;

const FRAME_HELPER_COUNT: u32 = 6;

const PRIVATE_MODULE_SAL: &str = "\
record Vec2
  x: Int32
  y: Int32
end

private function privHelper(edit dst: Vec2, delta: Vec2) returns Unit
  dst.x = dst.x + delta.x
  dst.y = dst.y + delta.y
end

private function privSliceWrite(edit buf: Slice<Int32>, idx: Int32, val: Int32) returns Unit
  if idx >= 0 and (idx as Int) < sliceLength(buf)
    sliceSet(edit buf, idx as Int, val)
  end
end

private function privScale(x: Int32) returns Int32
  return x * 3
end

function pubFn(x: Int32, y: Int32, dx: Int32, dy: Int32) returns Int32
  var v = Vec2(x: x, y: y)
  privHelper(edit v, Vec2(x: dx, y: dy))
  var arr: Array<Int32, 3> = [1, 2, 3]
  privSliceWrite(asEditSlice(edit arr), 1, privScale(v.x))
  return v.x + v.y + arrayGet(arr, 1)
end
";

const NAMESPACED_PRIVATE_SAL: &str = "\
namespace math
  record Pair
    a: Int32
    b: Int32
  end

  private function secretStep(edit dst: Pair, inc: Pair) returns Unit
    dst.a = dst.a + inc.a
    dst.b = dst.b + inc.b
  end

  function compute(x: Int32, y: Int32) returns Int32
    var p = Pair(a: x, b: y)
    secretStep(edit p, Pair(a: 5, b: 7))
    return p.a * 10 + p.b
  end
end
";

fn read_uleb32(bytes: &[u8], pos: &mut usize) -> u32 {
    let (mut val, mut shift) = (0u32, 0u32);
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

struct ParsedWasm {
    defined_funcs: u32,
    exports: Vec<(String, u8, u32)>,
}

fn parse_wasm_summary(bytes: &[u8]) -> ParsedWasm {
    assert!(bytes.len() >= 8 && &bytes[..8] == b"\0asm\x01\0\0\0", "valid wasm header");
    let mut pos = 8;
    let (mut defined_funcs, mut code_bodies) = (0u32, 0u32);
    let mut exports = Vec::new();
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb32(bytes, &mut pos) as usize;
        let end = pos + len;
        assert!(end <= bytes.len(), "section {id} truncated");
        let mut sec = pos;
        match id {
            3 => defined_funcs = read_uleb32(bytes, &mut sec),
            7 => {
                let count = read_uleb32(bytes, &mut sec);
                for _ in 0..count {
                    let name_len = read_uleb32(bytes, &mut sec) as usize;
                    let name = std::str::from_utf8(&bytes[sec..sec + name_len])
                        .expect("valid utf8 export name")
                        .to_string();
                    sec += name_len;
                    let kind = bytes[sec];
                    sec += 1;
                    let idx = read_uleb32(bytes, &mut sec);
                    exports.push((name, kind, idx));
                }
            }
            10 => code_bodies = read_uleb32(bytes, &mut sec),
            _ => {}
        }
        pos = end;
    }
    assert_eq!(defined_funcs, code_bodies, "section 3 and section 10 counts must match");
    ParsedWasm { defined_funcs, exports }
}

#[test]
fn private_functions_are_not_exported_or_abi_wrapped() {
    let priv_mod = check_sal(PRIVATE_MODULE_SAL);
    let priv_art = compile_module_wasm(&priv_mod).expect("compile private module to wasm");

    let pub_src = PRIVATE_MODULE_SAL.replace("private function ", "function ");
    let pub_art = compile_module_wasm(&check_sal(&pub_src)).expect("compile all-public baseline");
    let saved = pub_art.bytes.len().saturating_sub(priv_art.bytes.len());
    eprintln!(
        "wasm_private_exports: all-public={} bytes, private-helpers={} bytes, saved={} bytes",
        pub_art.bytes.len(),
        priv_art.bytes.len(),
        saved
    );

    assert_eq!(priv_art.exports, vec!["pubFn"]);

    let parsed = parse_wasm_summary(&priv_art.bytes);
    let export_names: Vec<&str> = parsed.exports.iter().map(|(n, _, _)| n.as_str()).collect();
    assert_eq!(export_names, vec!["memory", "pubFn", "__sal_sp_get", "__sal_sp_set"]);

    // Baseline all-public module emits 2 extra ABI entry guard wrappers (for `privHelper` and
    // `privSliceWrite`), whereas the private-helper module emits zero wrappers for them.
    let pub_summary = parse_wasm_summary(&pub_art.bytes);
    assert_eq!(
        pub_summary.defined_funcs - parsed.defined_funcs,
        2,
        "expected exactly 2 fewer defined functions (no ABI wrappers for privHelper / privSliceWrite)"
    );
    assert!(
        priv_art.bytes.len() < pub_art.bytes.len(),
        "private module ({} B) should be smaller than all-public baseline ({} B)",
        priv_art.bytes.len(),
        pub_art.bytes.len()
    );

    assert!(priv_art.js_loader.contains("pubFn:"), "pubFn must appear in ES bridge");
    for hidden in ["privHelper", "privSliceWrite", "privScale"] {
        assert!(
            !priv_art.js_loader.contains(hidden),
            "private function `{hidden}` leaked into ES bridge:\n{}",
            priv_art.js_loader
        );
    }

    // pubFn(10, 20, 3, 4): v = (13, 24), privScale(13) = 39, result = 13 + 24 + 39 = 76
    let got = run_wasm_with_runtime(&priv_art.bytes, "pubFn", &[10, 20, 3, 4]).expect("run pubFn");
    assert_eq!(got, 76);

    if node_available() {
        run_node_wasm_with_loader(
            &priv_art.bytes,
            &priv_art.js_loader,
            true,
            "if (e.pubFn(10, 20, 3, 4) !== 76) throw new Error('raw pubFn mismatch');\n\
             if (loaded.pubFn(10, 20, 3, 4) !== 76) throw new Error('loader pubFn mismatch');\n\
             for (const hidden of ['privHelper', 'privSliceWrite', 'privScale']) {\n\
               if (hidden in e) throw new Error('raw wasm exported private ' + hidden);\n\
               if (hidden in loaded || hidden in loaded.exports) throw new Error('loader exported private ' + hidden);\n\
             }",
        );
    }
}

#[test]
fn namespaced_private_and_explicit_entry_selection() {
    let module = check_sal(NAMESPACED_PRIVATE_SAL);
    let pub_ns = check_sal(&NAMESPACED_PRIVATE_SAL.replace("private function ", "function "));

    // Default compilation: only public `math::compute` is exported; `math::secretStep` stays
    // internal with zero ABI wrapper.
    let default_art = compile_module_wasm(&module).expect("compile namespaced module");
    let pub_ns_art = compile_module_wasm(&pub_ns).expect("compile public namespaced baseline");
    assert_eq!(default_art.exports, vec!["math::compute"]);
    let default_parsed = parse_wasm_summary(&default_art.bytes);
    let pub_ns_parsed = parse_wasm_summary(&pub_ns_art.bytes);
    let default_names: Vec<&str> = default_parsed.exports.iter().map(|(n, _, _)| n.as_str()).collect();
    assert_eq!(default_names, vec!["memory", "math::compute", "__sal_sp_get", "__sal_sp_set"]);
    assert_eq!(
        pub_ns_parsed.defined_funcs - default_parsed.defined_funcs,
        1,
        "expected 1 fewer defined function (no ABI wrapper for math::secretStep)"
    );
    assert!(!default_art.js_loader.contains("secretStep"));
    assert_eq!(
        run_wasm_with_runtime(&default_art.bytes, "math::compute", &[4, 2]).expect("run compute"),
        99
    );

    // Explicitly requesting a private function via `--entry` still exports and wraps it.
    let explicit_art = compile_module_wasm_for_entries(&module, Some(&["math::secretStep"]))
        .expect("compile explicit private entry");
    assert_eq!(explicit_art.exports, vec!["math::secretStep"]);
    let explicit_parsed = parse_wasm_summary(&explicit_art.bytes);
    let explicit_names: Vec<&str> = explicit_parsed.exports.iter().map(|(n, _, _)| n.as_str()).collect();
    assert_eq!(explicit_names, vec!["memory", "math::secretStep", "__sal_sp_get", "__sal_sp_set"]);
    let (_, _, exported_idx) = explicit_parsed
        .exports
        .iter()
        .find(|(n, _, _)| n == "math::secretStep")
        .expect("secretStep export");
    assert_eq!(*exported_idx, 1 + FRAME_HELPER_COUNT, "explicit entry should point at its ABI wrapper");
}

mod common;

use common::{check_sal, node_available, parse_wasm_sections, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;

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

fn section_func_count(bytes: &[u8]) -> usize {
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb(bytes, &mut pos);
        if id == 3 {
            let mut p = pos;
            return read_uleb(bytes, &mut p);
        }
        pos += len;
    }
    0
}

fn section_export_names(bytes: &[u8]) -> Vec<String> {
    let mut pos = 8;
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_uleb(bytes, &mut pos);
        if id == 7 {
            let end = pos + len;
            let mut p = pos;
            let count = read_uleb(bytes, &mut p);
            let mut names = Vec::with_capacity(count);
            for _ in 0..count {
                let nlen = read_uleb(bytes, &mut p);
                let name = String::from_utf8(bytes[p..p + nlen].to_vec()).expect("utf8 export");
                p += nlen + 1;
                let _ = read_uleb(bytes, &mut p);
                names.push(name);
            }
            assert_eq!(p, end);
            return names;
        }
        pos += len;
    }
    Vec::new()
}

#[test]
fn checked_i32_normal_and_overflow_traps() {
    let src = r#"
function addI32(a: Int32, b: Int32) returns Int32
  effects none
do
  return a + b
end

function subI32(a: Int32, b: Int32) returns Int32
  effects none
do
  return a - b
end

function mulI32(a: Int32, b: Int32) returns Int32
  effects none
do
  return a * b
end

function mixI32(a: Int32, b: Int32, c: Int32) returns Int32
  effects none
do
  return (a + b) * c - a
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile checked i32 wasm");
    let _ = parse_wasm_sections(&artifact.bytes);

    let export_names = section_export_names(&artifact.bytes);
    for helper in ["__sal_chk_i32_add", "__sal_chk_i32_sub", "__sal_chk_i32_mul"] {
        assert!(
            !export_names.iter().any(|n| n == helper),
            "internal helper {helper} must not be exported in Section 7"
        );
        assert!(
            !artifact.exports.iter().any(|n| n == helper),
            "internal helper {helper} must not appear in artifact.exports"
        );
    }

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            "if (e.addI32(10, 25) !== 35) throw new Error('add 10+25');\n\
             if (e.addI32(-10, 25) !== 15) throw new Error('add -10+25');\n\
             if (e.addI32(2147483647, 0) !== 2147483647) throw new Error('add MAX+0');\n\
             if (e.addI32(-2147483648, 0) !== -2147483648) throw new Error('add MIN+0');\n\
             if (e.addI32(2147483647, -1) !== 2147483646) throw new Error('add MAX-1');\n\
             if (e.addI32(-2147483648, 1) !== -2147483647) throw new Error('add MIN+1');\n\
             if (e.subI32(10, 25) !== -15) throw new Error('sub 10-25');\n\
             if (e.subI32(-2147483648, 0) !== -2147483648) throw new Error('sub MIN-0');\n\
             if (e.subI32(2147483647, 0) !== 2147483647) throw new Error('sub MAX-0');\n\
             if (e.subI32(-2147483647, 1) !== -2147483648) throw new Error('sub -MAX-1');\n\
             if (e.mulI32(12, -3) !== -36) throw new Error('mul 12*-3');\n\
             if (e.mulI32(46340, 46340) !== 2147395600) throw new Error('mul 46340^2');\n\
             if (e.mulI32(-2147483648, 1) !== -2147483648) throw new Error('mul MIN*1');\n\
             if (e.mulI32(2147483647, -1) !== -2147483647) throw new Error('mul MAX*-1');\n\
             if (e.mixI32(7, 5, 4) !== 41) throw new Error('mixI32');\n\
             if (loaded.mixI32(7, 5, 4) !== 41) throw new Error('loaded mixI32');\n\
             mustTrap('add MAX+1', () => e.addI32(2147483647, 1));\n\
             mustTrap('add MIN-1', () => e.addI32(-2147483648, -1));\n\
             mustTrap('sub MIN-1', () => e.subI32(-2147483648, 1));\n\
             mustTrap('sub MAX+1', () => e.subI32(2147483647, -1));\n\
             mustTrap('mul 100000*100000', () => e.mulI32(100000, 100000));\n\
             mustTrap('mul -100000*100000', () => e.mulI32(-100000, 100000));\n\
             mustTrap('mul MIN*-1', () => e.mulI32(-2147483648, -1));\n\
             mustTrap('loaded add MAX+1', () => loaded.addI32(2147483647, 1));\n\
             mustTrap('loaded sub MIN-1', () => loaded.subI32(-2147483648, 1));\n\
             mustTrap('loaded mul 100000*100000', () => loaded.mulI32(100000, 100000));\n\
             if (loaded.addI32(1, 2) !== 3) throw new Error('recovery after traps');",
        );
    }
}

#[test]
fn checked_i32_thirty_ops_is_compact() {
    let mut body = String::from("  var acc: Int32 = a\n");
    for i in 0..10 {
        body.push_str("  acc = acc + b\n");
        body.push_str("  acc = acc * (2 as Int32)\n");
        body.push_str(&format!("  acc = acc - ({i} as Int32)\n"));
    }
    body.push_str("  return acc\n");
    let src = format!(
        "function chain30(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n{body}end\n"
    );
    let artifact = compile_module_wasm(&check_sal(&src)).expect("compile chain30 wasm");
    let _ = parse_wasm_sections(&artifact.bytes);
    eprintln!("chain30 wasm size: {} bytes", artifact.bytes.len());

    // 30 checked Int32 ops inline was 1696 bytes (~40 bytes/op);
    // with shared helpers the entire module is well under 900 bytes.
    assert!(
        artifact.bytes.len() < 900,
        "expected compact chain30 wasm (< 900 bytes), got {} bytes",
        artifact.bytes.len()
    );

    if node_available() {
        let mut expected: i32 = 1;
        for i in 0..10 {
            expected = expected.checked_add(1).expect("add");
            expected = expected.checked_mul(2).expect("mul");
            expected = expected.checked_sub(i).expect("sub");
        }
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            true,
            &format!(
                "if (e.chain30(1, 1) !== {expected}) throw new Error('chain30(1,1) got ' + e.chain30(1, 1));\n\
                 mustTrap('chain30 overflow', () => e.chain30(100000000, 1));"
            ),
        );
    }
}

#[test]
fn checked_i32_helpers_lazy_and_wipe_stack_on_trap() {
    // A module with no Int32 arithmetic emits only 1 SAL fn + 6 frame helpers = 7 functions.
    let no_i32 = "function id64(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";
    let no_i32_art = compile_module_wasm(&check_sal(no_i32)).expect("compile id64");
    assert_eq!(section_func_count(&no_i32_art.bytes), 7);

    // A module with only Int32 `+` emits lazily: 1 SAL fn + 6 frame helpers + 1 checked helper = 8.
    let add_only =
        "function inc32(x: Int32) returns Int32\n  effects none\ndo\n  return x + (1 as Int32)\nend\n";
    let add_only_art = compile_module_wasm(&check_sal(add_only)).expect("compile inc32");
    assert_eq!(section_func_count(&add_only_art.bytes), 8);

    // Trapping inside a helper still runs `$trap_wipe` and rewinds `$sp` across repeated traps.
    let zeros = vec!["0 as Int32"; 256].join(", ");
    let framed = format!(
        "record Buf\n  a: Array<Int32, 256>\nend\n\
         function framedAdd(x: Int32, y: Int32) returns Int32\n  effects none\ndo\n\
           let b = Buf(a: [{zeros}])\n\
           return arrayGet(b.a, 0) + (x + y)\n\
         end\n"
    );
    let framed_art = compile_module_wasm(&check_sal(&framed)).expect("compile framedAdd");
    if node_available() {
        run_node_wasm_with_loader(
            &framed_art.bytes,
            &framed_art.js_loader,
            true,
            "for (let k = 0; k < 40; k++) mustTrap('framed overflow ' + k, () => e.framedAdd(2147483647, 1));\n\
             if (e.framedAdd(20, 22) !== 42) throw new Error('framedAdd after 40 traps');\n\
             for (let k = 0; k < 40; k++) mustTrap('loaded framed overflow ' + k, () => loaded.framedAdd(2147483647, 1));\n\
             if (loaded.framedAdd(20, 22) !== 42) throw new Error('loaded framedAdd after 40 traps');",
        );
    }
}

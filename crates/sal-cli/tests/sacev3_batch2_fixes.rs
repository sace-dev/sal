//! End-to-end regressions for Batch 2 of the sace-v3 field report:
//! SAL-4 (`wrappingAdd`/`Sub`/`Mul`), SAL-3 (`Slice<T>` prop generators),
//! SAL-10 (WASM `--entry` + 128-bit ints), SAL-11 (`emit rust` / `emit js` parity).

use std::path::{Path, PathBuf};
use std::process::Command;

fn sal_bin() -> &'static str {
    env!("CARGO_BIN_EXE_sal")
}

fn temp_case_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_batch2_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");
    dir
}

fn write_case(dir: &Path, name: &str, src: &str) -> PathBuf {
    let p = dir.join(name);
    std::fs::write(&p, src).expect("write sal test file");
    p
}

const SAL4_HASH_MIXER: &str = r#"
function splitmix64(x: UInt64) returns UInt64
    var z: UInt64 = wrappingAdd(x, 0x9E3779B97F4A7C15)
    z = wrappingMul(z ^ (z >> 30), 0xBF58476D1CE4E5B9)
    z = wrappingMul(z ^ (z >> 27), 0x94D049BB133111EB)
    return z ^ (z >> 31)
end

function wrapAllWidths(a: UInt8, b: Int8, c: UInt16, d: Int64) returns Int
    let w8: UInt8 = wrappingAdd(a, 255)
    let s8: Int8 = wrappingSub(b, 127)
    let m16: UInt16 = wrappingMul(c, 65535)
    let m64: Int64 = wrappingMul(d, 0x7FFFFFFFFFFFFFFF)
    return (w8 as Int) + (s8 as Int) + (m16 as Int) + m64
end

function wrap128(a: UInt128, b: UInt128) returns UInt128
    let sum = wrappingAdd(a, b)
    let diff = wrappingSub(sum, 1)
    return wrappingMul(diff, 0x9E3779B97F4A7C15)
end

function wrapInt128(a: Int128, b: Int128) returns Int128
    return wrappingSub(wrappingAdd(a, b), wrappingMul(a, 3))
end

test "sal4 splitmix64"
    let expectedMix: UInt64 = 0xE220A8397B1DCDAF
    assertEq(splitmix64(0), expectedMix)
end

test "sal4 narrow widths"
    assertEq(wrappingAdd(255 as UInt8, 1), 0 as UInt8)
    assertEq(wrappingSub(0 as UInt8, 1), 255 as UInt8)
    assertEq(wrappingMul(65535 as UInt16, 65535), 1 as UInt16)
    let min8: Int8 = -128
    assertEq(wrappingAdd(127 as Int8, 1), min8)
    assertEq(wrappingSub(min8, 1), 127 as Int8)
end

test "sal4 128-bit"
    let max128: UInt128 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
    assertEq(wrappingAdd(max128, 1), 0 as UInt128)
    assertEq(wrappingSub(0 as UInt128, 1), max128)
    assertEq(wrappingMul(max128, max128), 1 as UInt128)
    let golden128: UInt128 = 0x9E3779B97F4A7C15
    assertEq(wrap128(max128, 3), golden128)
    assertEq(wrapInt128(10, 5), -15 as Int128)
end

law wrapAddCommutative(a: UInt64, b: UInt64)
    ensures wrappingAdd(a, b) == wrappingAdd(b, a)
end
"#;

#[test]
fn sal4_wrapping_arith_check_test_llvm_lean_and_emitters() {
    let dir = temp_case_dir("sal4");
    let src = write_case(&dir, "wrap.sal", SAL4_HASH_MIXER);

    // 1. sal check + sal test (Cranelift JIT + prop law)
    let out = Command::new(sal_bin()).args(["test"]).arg(&src).output().expect("sal test");
    assert!(out.status.success(), "sal test failed:\n{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));

    // 2. LLVM -O3 builds cleanly
    let obj_o3 = dir.join("wrap_o3.o");
    let out = Command::new(sal_bin())
        .args(["build", "--target", "native", "--release", "-o"])
        .arg(&obj_o3)
        .arg(&src)
        .output()
        .expect("sal build o3");
    assert!(out.status.success(), "LLVM -O3 failed:\n{}", String::from_utf8_lossy(&out.stderr));

    // 3. Lean 4 kernel proof proves splitmix64 and wrap128 trivially fault-free!
    let lean_out = Command::new(sal_bin())
        .args(["emit", "lean", "--prove=kernel", "--entry", "splitmix64", "--entry", "wrap128"])
        .arg(&src)
        .output()
        .expect("sal emit lean");
    assert!(
        lean_out.status.success(),
        "Lean kernel proof failed:\n{}\n{}",
        String::from_utf8_lossy(&lean_out.stdout),
        String::from_utf8_lossy(&lean_out.stderr)
    );

    // 4. Emit C, Rust (including 128-bit), JS, Swift, Kotlin, WGSL, ST
    for target in ["c", "rust"] {
        let e = Command::new(sal_bin()).args(["emit", target]).arg(&src).output().expect("sal emit");
        assert!(e.status.success(), "sal emit {target} failed:\n{}", String::from_utf8_lossy(&e.stderr));
    }
    let src32 = write_case(
        &dir,
        "wrap32.sal",
        "function mix32(a: UInt32, b: UInt32) returns UInt32\n  return wrappingMul(wrappingAdd(a, b), wrappingSub(a, 1))\nend\n",
    );
    for target in ["js", "swift", "kotlin", "wgsl", "st"] {
        let e = Command::new(sal_bin()).args(["emit", target]).arg(&src32).output().expect("sal emit");
        assert!(e.status.success(), "sal emit {target} failed:\n{}", String::from_utf8_lossy(&e.stderr));
    }

    // 5. Compile emitted C with -std=c11 -Wall -Wextra -Werror
    let c_emit = Command::new(sal_bin()).args(["emit", "c"]).arg(&src).output().expect("emit c");
    let c_path = dir.join("wrap.c");
    std::fs::write(&c_path, &c_emit.stdout).expect("write c");
    let c_obj = dir.join("wrap_c.o");
    let cc = Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-Wno-unused-function", "-c"])
        .arg(&c_path)
        .args(["-o"])
        .arg(&c_obj)
        .output()
        .expect("cc");
    assert!(cc.status.success(), "cc failed:\n{}", String::from_utf8_lossy(&cc.stderr));

    // 6. Compile emitted Rust with rustc --crate-type lib
    let rs_emit = Command::new(sal_bin()).args(["emit", "rust"]).arg(&src).output().expect("emit rust");
    let rs_path = dir.join("wrap.rs");
    std::fs::write(&rs_path, &rs_emit.stdout).expect("write rs");
    let rs_lib = dir.join("libwrap.rlib");
    let rc = Command::new("rustc")
        .args(["--edition=2021", "--crate-type=lib", "-o"])
        .arg(&rs_lib)
        .arg(&rs_path)
        .output()
        .expect("rustc");
    assert!(rc.status.success(), "rustc failed:\n{}", String::from_utf8_lossy(&rc.stderr));
}

#[test]
fn sal3_slice_law_generation_shrinking_and_replay() {
    let dir = temp_case_dir("sal3");
    let ok_src = write_case(
        &dir,
        "slice_laws.sal",
        r#"
record Pair
    a: Int
    b: UInt8
end

function sumBytes(s: Slice<UInt8>) returns Int
    var acc = 0
    for i in 0..sliceLength(s)
        acc = acc + (sliceGet(s, i) as Int)
    end
    return acc
end

law sliceLenNonNeg(s: Slice<Int>)
    ensures sliceLength(s) >= 0
end

law subSlicePrefixLen(s: Slice<UInt8>, n: Int)
    requires n >= 0 and n <= sliceLength(s)
    ensures sliceLength(subSlice(s, 0, n)) == n
end

law sumBytesNonNeg(s: Slice<UInt8>)
    ensures sumBytes(s) >= 0
end

law pairSliceLen(s: Slice<Pair>)
    ensures sliceLength(s) >= 0
end
"#,
    );
    let out = Command::new(sal_bin()).args(["test", "--no-prop-cache"]).arg(&ok_src).output().expect("sal test ok");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success(), "SAL-3 positive slice laws failed:\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("4 passed, 0 failed, 0 skipped"), "expected 4 passed slice laws, got:\n{stdout}");

    // Refuted slice law: must shrink to minimal 1-element slice `[5]` and replay from .sal-cache
    let bad_src = write_case(
        &dir,
        "slice_bad.sal",
        r#"
law noElementAtLeastFive(s: Slice<Int>)
    ensures sliceLength(s) == 0 or sliceGet(s, 0) < 5
end
"#,
    );
    let first = Command::new(sal_bin()).args(["test"]).arg(&bad_src).output().expect("sal test bad 1");
    let s1 = String::from_utf8_lossy(&first.stdout);
    assert!(!first.status.success(), "expected bad slice law to fail:\n{s1}");
    assert!(s1.contains("s = [5]"), "expected shrunk minimal counterexample `s = [5]`, got:\n{s1}");

    let second = Command::new(sal_bin()).args(["test"]).arg(&bad_src).output().expect("sal test bad 2");
    let s2 = String::from_utf8_lossy(&second.stdout);
    assert!(!second.status.success(), "expected replay to fail:\n{s2}");
    assert!(s2.contains("replayed from .sal-cache regression"), "expected regression replay, got:\n{s2}");
    assert!(s2.contains("s = [5]"), "expected replayed counterexample `s = [5]`, got:\n{s2}");
}

#[test]
fn sal10_wasm_entry_pruning_and_128bit_execution() {
    let dir = temp_case_dir("sal10");
    // File A uses heap-only String/Pool which would block full-module WASM builds.
    let heap_file = write_case(
        &dir,
        "heap_only.sal",
        r#"
function unusedHeapFn(s: String) returns String
    return s
end
"#,
    );
    // File B uses UInt128 and Int128 arithmetic, wrapping mul, shifts, rotates, div/rem, casts, popCount, match.
    let wide_file = write_case(
        &dir,
        "wide_math.sal",
        r#"
function wideWrapCheck(a: UInt64, b: UInt64) returns UInt64
    let x: UInt128 = (a as UInt128) << 64 | (b as UInt128)
    let m: UInt128 = 0x9E3779B97F4A7C15
    let y = wrappingMul(wrappingAdd(x, m), 3)
    let r = rotateLeft(y, 17)
    let lo: UInt64 = (r & 0xFFFFFFFFFFFFFFFF) as UInt64
    let hi: UInt64 = (r >> 64) as UInt64
    return lo ^ hi
end

function wideSignedCheck(a: Int64, b: Int64) returns Int64
    let x: Int128 = (a as Int128) * (b as Int128)
    let q = x / 7
    let r = x % 7
    let ok = if q * 7 + r == x
        1
    else
        0
    end
    let pc = popCount(x)
    let tag = match (a as Int128)
        case 0
            10
        case 42
            20
        else
            30
    end
    return ok * 1000 + pc * 10 + tag
end

function wideOverflowTrap(a: UInt64) returns UInt64
    let max128: UInt128 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF
    let boom = max128 + (a as UInt128)
    return (boom & 0xFFFFFFFFFFFFFFFF) as UInt64
end
"#,
    );

    let wasm_out = dir.join("wide.wasm");
    let build = Command::new(sal_bin())
        .args(["build", "--target", "wasm", "--entry", "wideWrapCheck", "--entry", "wideSignedCheck", "--entry", "wideOverflowTrap", "-o"])
        .arg(&wasm_out)
        .arg(&heap_file)
        .arg(&wide_file)
        .output()
        .expect("sal build wasm");
    assert!(
        build.status.success(),
        "sal build --target wasm --entry failed:\n{}\n{}",
        String::from_utf8_lossy(&build.stdout),
        String::from_utf8_lossy(&build.stderr)
    );
    assert!(wasm_out.exists(), "expected wide.wasm");

    // Execute the compiled WASM module under Node.js and cross-check against exact Rust u128/i128 math!
    if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let expected_wrap = {
            let a: u64 = 0x1234_5678_9ABC_DEF0;
            let b: u64 = 0xFEDC_BA98_7654_3210;
            let x: u128 = (u128::from(a) << 64) | u128::from(b);
            let m: u128 = 0x9E37_79B9_7F4A_7C15;
            let y = x.wrapping_add(m).wrapping_mul(3);
            let r = y.rotate_left(17);
            ((r & u128::from(u64::MAX)) as u64) ^ ((r >> 64) as u64)
        };
        let expected_signed: i64 = {
            let x: i128 = 42_i128 * -100000_i128;
            1000 + i64::from(x.count_ones()) * 10 + 20
        };
        let script = format!(
            r#"
const fs = require('fs');
const bytes = fs.readFileSync(process.argv[2]);
(async () => {{
  const {{ instance }} = await WebAssembly.instantiate(bytes, {{}});
  const e = instance.exports;
  const w = BigInt.asUintN(64, e.wideWrapCheck(0x123456789ABCDEF0n, BigInt.asIntN(64, 0xFEDCBA9876543210n)));
  if (w !== {expected_wrap}n) {{ console.error('wrap mismatch', w.toString(16), 'vs', ({expected_wrap}n).toString(16)); process.exit(2); }}
  const s = e.wideSignedCheck(42n, -100000n);
  if (s !== {expected_signed}n) {{ console.error('signed mismatch', s, 'vs', {expected_signed}n); process.exit(3); }}
  let trapped = false;
  try {{ e.wideOverflowTrap(1n); }} catch (_) {{ trapped = true; }}
  if (!trapped) {{ console.error('expected UInt128 overflow trap'); process.exit(4); }}
  if (e.unusedHeapFn) {{ console.error('unusedHeapFn was not pruned'); process.exit(5); }}
}})().catch(err => {{ console.error(err); process.exit(1); }});
"#
        );
        let js = dir.join("run.cjs");
        std::fs::write(&js, script).expect("write run.cjs");
        let run = Command::new("node").arg(&js).arg(&wasm_out).output().expect("node");
        assert!(
            run.status.success(),
            "WASM 128-bit execution failed:\n{}\n{}",
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr)
        );
    }
}

#[test]
fn sal11_emit_rust_and_js_edit_slice_and_temp_view_parity() {
    let dir = temp_case_dir("sal11");
    let src = write_case(
        &dir,
        "codec_parity.sal",
        r#"
function writeOne(edit buf: Slice<UInt8>, idx: Int, val: UInt8) returns Int
    sliceSet(edit buf, idx, val)
    return idx + 1
end

function writeTwo(edit buf: Slice<UInt8>, a: UInt8, b: UInt8) returns Int
    let n1 = writeOne(edit buf, 0, a)
    let n2 = writeOne(edit buf, n1, b)
    return n2
end

function tempViewSum() returns Int
    return sliceGet(asSlice([10, 20, 30]), 1) + sliceLength(asSlice([1, 2, 3, 4]))
end

function runCodec() returns Int
    var raw: Array<UInt8, 4> = [0, 0, 0, 0]
    let written = writeTwo(asEditSlice(edit raw), 17, 25)
    let sum = (arrayGet(raw, 0) as Int) + (arrayGet(raw, 1) as Int)
    return written * 1000 + sum * 10 + tempViewSum()
end
"#,
    );

    // 1. Emit Rust, compile as executable with main(), and verify exact output (2*1000 + 42*10 + 24 = 2444)!
    let rs_out = Command::new(sal_bin()).args(["emit", "rust"]).arg(&src).output().expect("emit rust");
    assert!(rs_out.status.success(), "sal emit rust failed:\n{}", String::from_utf8_lossy(&rs_out.stderr));
    let mut rs_code = String::from_utf8_lossy(&rs_out.stdout).into_owned();
    rs_code.push_str("\nfn main() { assert_eq!(runCodec(), 2444); }\n");
    let rs_path = dir.join("codec.rs");
    let rs_bin = dir.join("codec_rs_bin");
    std::fs::write(&rs_path, &rs_code).expect("write codec.rs");
    let rc = Command::new("rustc").args(["--edition=2021", "-o"]).arg(&rs_bin).arg(&rs_path).output().expect("rustc");
    assert!(rc.status.success(), "rustc failed:\n{}\n---CODE---\n{rs_code}", String::from_utf8_lossy(&rc.stderr));
    let run_rs = Command::new(&rs_bin).output().expect("run rs bin");
    assert!(run_rs.status.success(), "Rust binary failed:\n{}", String::from_utf8_lossy(&run_rs.stderr));

    // 2. Emit JS and execute under Node.js (verifying exact output 2444n)!
    let js_out = Command::new(sal_bin()).args(["emit", "js"]).arg(&src).output().expect("emit js");
    assert!(js_out.status.success(), "sal emit js failed:\n{}", String::from_utf8_lossy(&js_out.stderr));
    if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let mut js_code = String::from_utf8_lossy(&js_out.stdout).into_owned();
        js_code.push_str("\nif (runCodec() !== 2444n) { console.error('js mismatch:', runCodec()); process.exit(2); }\n");
        let js_path = dir.join("codec.mjs");
        std::fs::write(&js_path, &js_code).expect("write codec.mjs");
        let run_js = Command::new("node").arg(&js_path).output().expect("node");
        assert!(run_js.status.success(), "JS execution failed:\n{}\n{}\n---CODE---\n{js_code}", String::from_utf8_lossy(&run_js.stdout), String::from_utf8_lossy(&run_js.stderr));
    }
}

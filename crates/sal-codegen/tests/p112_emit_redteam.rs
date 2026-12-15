//! Red-team regressions for the Phase 1.1.2 Wave 2B source emitters: Swift UTF-8 `String`
//! equality and recursive `SalEq` (NaN at any nesting depth, inside records and choices),
//! fail-closed rvalue-backed slices on C11 / Rust, C11 text builtins and `--header` slice
//! typedefs, contract-only view helpers and `sal_rt_dec_hash` on every Decimal-capable target.
//! Every case runs live on each available toolchain (`None` = must trap).

mod common;

use std::fs;
use std::process::Command;
use common::{TempDir, check_sal, node_available, run_hosted_emitted};
use sal_codegen::emit::{CEmitOptions, emit_c_with_options};
use sal_codegen::{EmitError, EmitTarget, emit_module};

fn emit(src: &str, target: EmitTarget) -> String {
    emit_module(&check_sal(src), target).unwrap_or_else(|e| panic!("emit {target:?}: {e}\n{src}"))
}

// @sace-calls run_hosted_emitted
/// Asserts `entry(k)` on every available target in `targets` against `want` (`None` = trap).
fn expect_on(targets: &[EmitTarget], src: &str, want: &[(i64, Option<i64>)]) {
    let ks: Vec<i64> = want.iter().map(|w| w.0).collect();
    let module = check_sal(src);
    for &target in targets {
        let Some(got) = run_hosted_emitted(target, &module, "entry", false, "p112rt", &ks) else {
            eprintln!("skipping {target:?}: toolchain unavailable");
            continue;
        };
        eprintln!("ran {target:?}: {got:?}");
        for (&(k, expected), out) in want.iter().zip(got) {
            assert_eq!(out, expected.map(|v| v.to_string()), "{target:?} entry({k})\n{}", emit(src, target));
        }
    }
}

const FLAG: &str = "function flag(c: Bool, k: Int) returns Int\n  if c\n    return k\n  end\n  return 0\nend\n";

/// P0-7: NFC `é` and NFD `e\u{301}` differ byte-wise, so SAL `==` is false on every backend
/// (Swift's own `String ==` treats them as canonically equivalent).
fn nfc_nfd_src() -> String {
    format!(
        "{FLAG}record Named\n  label: String\nend\n\
         function entry(k: Int) returns Int\n  let nfc = \"\u{e9}\"\n  let nfd = \"e\u{301}\"\n  let same = \"\u{e9}\"\n  \
         return flag(nfc == nfd, 1) + flag(nfc != nfd, 2) + flag(nfc == same, 4) + flag(Named(label: nfc) == Named(label: nfd), 8) + flag(nfd < nfc, 16) + k\nend\n"
    )
}

#[test]
fn p0_7_swift_string_equality_is_utf8_bytewise() {
    let src = nfc_nfd_src();
    let swift = emit(&src, EmitTarget::Swift);
    assert!(swift.contains(".utf8.elementsEqual("), "{swift}");
    expect_on(&[EmitTarget::Swift, EmitTarget::Rust, EmitTarget::Js], &src, &[(0, Some(22))]);
}

/// P0-8: a NaN never equals itself, however deeply nested (3D arrays, record and choice fields).
const NAN_DEEP: &str = "record Holder\n  xs: Array<Float, 1>\nend\n\
choice Slot\n  Empty\n  Held(xs: Array<Float, 1>)\nend\n\
function entry(k: Int) returns Int\n  let z: Float = 0.0\n  let cube: Array<Array<Array<Float, 1>, 1>, 1> = [[[z / z]]]\n  let h = Holder(xs: [z / z])\n  let s = Held(xs: [z / z])\n  var r: Int = k\n\
  if cube == cube\n    r = r + 1\n  end\n  if cube != cube\n    r = r + 2\n  end\n  if h == h\n    r = r + 4\n  end\n  if h != h\n    r = r + 8\n  end\n\
  if s == s\n    r = r + 16\n  end\n  if Empty == Empty\n    r = r + 32\n  end\n  return r\nend\n";

#[test]
fn p0_8_swift_nan_equality_recurses_through_arrays_records_and_choices() {
    let swift = emit(NAN_DEEP, EmitTarget::Swift);
    assert!(swift.contains("protocol SalEq") && swift.contains("extension Holder: SalEq") && swift.contains("extension Slot: SalEq"), "{swift}");
    assert!(!swift.contains("salArrEq"), "{swift}");
    expect_on(&[EmitTarget::Swift, EmitTarget::Rust, EmitTarget::Js], NAN_DEEP, &[(0, Some(42))]);
}

/// P0-9: views re-pointed inside a branch borrow variables only, so C11 never keeps a pointer
/// into an expired compound literal and Rust never drops a borrowed temporary.
const BRANCH_SLICE: &str = "function entry(k: Int) returns Int\n  let a: Array<Int, 3> = [1, 2, 3]\n  let b: Array<Int, 3> = [7, 8, 9]\n  var s = asSlice(a)\n  if k > 0\n    s = asSlice(b)\n  end\n\
  if k == 2\n    return sliceGet(s, 5)\n  end\n  return sliceGet(s, 1) * 10 + sliceLength(subSlice(s, 1, 3))\nend\n";

#[test]
fn p0_9_branch_slices_execute_and_rvalue_slices_fail_closed() {
    let all = [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Js];
    expect_on(&all, BRANCH_SLICE, &[(0, Some(22)), (1, Some(82)), (2, None)]);
    // The checker rejects `asSlice` over a temporary; an unchecked module still fails closed.
    let raw = "function entry(k: Int) returns Int\n  var s = asSlice([1, 2, 3])\n  if k > 0\n    s = asSlice([4, 5, 6])\n  end\n  return sliceGet(s, 0)\nend\n";
    let module = sal_core::parse_module(raw).unwrap_or_else(|e| panic!("parse: {e}"));
    assert!(sal_core::check_module(&module).is_err(), "the checker must reject rvalue-backed slices");
    for target in all {
        match emit_module(&module, target) {
            Err(EmitError::Unsupported { construct, .. }) => assert!(construct.contains("temporary array"), "{target:?}: {construct}"),
            Ok(code) => panic!("{target:?} emitted an rvalue-backed slice:\n{code}"),
        }
    }
}

/// P1-3: C11 `String` `==` / ordering / structural `hash` / byte access (through `strcmp`,
/// `strlen` and the bounds-checked `sal_str_byte_at`) match Rust bit for bit; `entry(4)` traps.
fn text_src() -> String {
    format!(
        "{FLAG}function half(h: UInt64, hi: Bool) returns Int\n  if hi\n    return (h >> 32) as Int\n  end\n  return (h & 4294967295) as Int\nend\n\
         record Named\n  label: String\nend\n\
         function entry(k: Int) returns Int\n  let a = \"abc\"\n  let b = \"abd\"\n  let e = \"\u{e9}\"\n  if k == 0\n    \
         return flag(a == \"abc\", 1) + flag(a != b, 2) + flag(a < b, 4) + flag(\"ab\" < a, 8) + flag(b > a, 16) + flag(e > a, 32) + flag(a <= a, 64)\n  end\n  \
         if k == 1 or k == 2\n    return half(hash(a), k == 1)\n  end\n  if k == 3\n    return stringLength(e) * 1000 + stringByteAt(e, 1)\n  end\n  \
         if k == 5\n    return flag(Named(label: a) == Named(label: \"abc\"), 1) + flag(Named(label: e) == Named(label: \"e\u{301}\"), 2)\n  end\n  \
         return stringByteAt(a, 5)\nend\n"
    )
}

#[test]
fn p1_3_c11_strings_compare_order_and_hash_like_rust() {
    let src = text_src();
    let c = emit(&src, EmitTarget::C);
    assert!(c.contains("strcmp(") && c.contains("sal_str_byte_at(") && c.contains("\"\\303\\251\""), "{c}");
    let ks = [0, 1, 2, 3, 4, 5];
    let rust = run_hosted_emitted(EmitTarget::Rust, &check_sal(&src), "entry", false, "p112rt", &ks).unwrap_or_default();
    let want: Vec<(i64, Option<i64>)> = ks.iter().zip(&rust).map(|(&k, r)| (k, r.as_deref().and_then(|v| v.parse().ok()))).collect();
    assert_eq!(want.first().and_then(|w| w.1), Some(127), "Rust reference: {rust:?}");
    assert_eq!(want.get(3).and_then(|w| w.1), Some(2_169), "Rust reference: {rust:?}");
    assert_eq!(want.get(4).and_then(|w| w.1), None, "Rust reference: {rust:?}");
    assert_eq!(want.get(5).and_then(|w| w.1), Some(1), "Rust reference: {rust:?}");
    expect_on(&[EmitTarget::C, EmitTarget::Swift, EmitTarget::Js], &src, &want);
    let nul = check_sal("function entry(k: Int) returns Int\n  return stringLength(\"a\u{0}b\") + k\nend\n");
    match emit_module(&nul, EmitTarget::C) {
        Err(EmitError::Unsupported { construct, .. }) => assert!(construct.contains("NUL"), "{construct}"),
        Ok(code) => panic!("C11 must reject an embedded NUL:\n{code}"),
    }
}

const HEADER_SRC: &str = "function second(xs: Slice<Int>) returns Int\n  return sliceGet(xs, 1)\nend\n";

/// P1-4: `--header` declares the `sal_slice_*` typedefs its prototypes use, so a separate
/// translation unit including only the header compiles and links against the emitted C.
#[test]
fn p1_4_c11_header_declares_slice_typedefs_and_links() {
    let module = check_sal(HEADER_SRC);
    let header = emit_c_with_options(&module, CEmitOptions { emit_header: true, fault_flag: false }).unwrap_or_else(|e| panic!("header: {e}"));
    assert!(header.contains("typedef struct { const int64_t *base; int64_t len; } sal_slice_int64_t;"), "{header}");
    let dir = TempDir::new("p112rt_header");
    let body = emit(HEADER_SRC, EmitTarget::C);
    let main = "#include \"prog.h\"\n#include <stdio.h>\nint main(void) {\n  static const int64_t xs[3] = { 4, 5, 6 };\n  sal_slice_int64_t s = { xs, 3 };\n  printf(\"%lld\\n\", (long long)second(s));\n  return 0;\n}\n";
    for (file, text) in [("prog.h", header.as_str()), ("prog.c", body.as_str()), ("main.c", main)] {
        fs::write(dir.path().join(file), text).unwrap_or_else(|e| panic!("write {file}: {e}"));
    }
    let bin = dir.path().join("prog");
    let out = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).arg(dir.path().join("prog.c")).arg(dir.path().join("main.c")).arg("-o").arg(&bin).output().unwrap_or_else(|e| panic!("spawn cc: {e}"));
    assert!(out.status.success(), "cc failed:\n{}\n{header}", String::from_utf8_lossy(&out.stderr));
    let run = Command::new(&bin).output().unwrap_or_else(|e| panic!("run: {e}"));
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "5");
}

/// P1-2: slice and text builtins used only in `requires` / `ensures` still get their helpers.
const CONTRACT_VIEWS: &str = "function guarded(xs: Array<Int, 3>, s: String) returns Int\n  requires sliceGet(asSlice(xs), 0) > 0 and stringLength(s) > 1\n  ensures result == sliceLength(asSlice(xs))\ndo\n  return 3\nend\n\
function entry(k: Int) returns Int\n  let a: Array<Int, 3> = [k, 2, 3]\n  if k == 2\n    return guarded(a, \"x\")\n  end\n  return guarded(a, \"ab\")\nend\n";

#[test]
fn p1_2_contract_only_view_and_text_helpers_are_emitted() {
    let js = emit(CONTRACT_VIEWS, EmitTarget::Js);
    assert!(js.contains("function salSliceGet") && js.contains("function salUtf8"), "{js}");
    let swift = emit(CONTRACT_VIEWS, EmitTarget::Swift);
    assert!(swift.contains("func salSliceGet"), "{swift}");
    let all = [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Js];
    expect_on(&all, CONTRACT_VIEWS, &[(1, Some(3)), (0, None), (2, None)]);
}

/// P2-3: WGSL / Structured Text name the view that an unannotated `let` or a `unit` alias hides.
#[test]
fn p2_3_wgsl_and_st_reject_hidden_views_with_crisp_diagnostics() {
    let hidden = check_sal("function entry(k: Int32) returns Int32\n  let a: Array<Int32, 2> = [1, 2]\n  let s = asSlice(a)\n  return sliceGet(s, 0) + k\nend\n");
    let aliased = sal_core::parse_module("unit Window: Slice<Int32>\nrecord Frame\n  w: Window\nend\n").unwrap_or_else(|e| panic!("parse: {e}"));
    for (target, name) in [(EmitTarget::Wgsl, "wgsl"), (EmitTarget::St, "st")] {
        for module in [&hidden, &aliased] {
            match emit_module(module, target) {
                Err(EmitError::Unsupported { target: t, construct }) => {
                    assert_eq!(t, name);
                    assert!(construct.contains("borrowed Slice views"), "{name}: {construct}");
                }
                Ok(code) => panic!("{name} must reject the hidden view:\n{code}"),
            }
        }
    }
    let boxed = sal_core::parse_module("unit Boxed: Own<Int>\nrecord Holder\n  b: Boxed\nend\n").unwrap_or_else(|e| panic!("parse: {e}"));
    match emit_module(&boxed, EmitTarget::Rust) {
        Err(EmitError::Unsupported { construct, .. }) => assert!(construct.contains("heap runtime"), "{construct}"),
        Ok(code) => panic!("an aliased Own box must fail closed:\n{code}"),
    }
}

/// P1-6: `hash` of a `Decimal` (`sal_rt_dec_hash`) normalizes trailing zeros and folds the full
/// 128-bit mantissa identically on the JIT, both WebAssembly hosts and every source emitter.
const DEC_HASH: &str = "function flag(c: Bool, k: Int) returns Int\n  if c\n    return k\n  end\n  return 0\nend\n\
function half(h: UInt64, hi: Bool) returns Int\n  if hi\n    return (h >> 32) as Int\n  end\n  return (h & 4294967295) as Int\nend\n\
record Price\n  amount: Decimal\nend\n\
function pick(k: Int) returns Decimal\n  if k < 2\n    return 1.50\n  end\n  if k < 4\n    return -123456789012345678901234.5\n  end\n  return 0.00\nend\n\
function entry(k: Int) returns Int\n  if k == 6\n    let a: Decimal = 1.5\n    \
return flag(hash(pick(0)) == hash(a), 1) + flag(hash(Price(amount: pick(0))) == hash(Price(amount: 1.500)), 2) + flag(hash(pick(4)) == hash(pick(5)), 4)\n  end\n  \
return half(hash(pick(k)), k % 2 == 0)\nend\n";

#[test]
fn p1_6_decimal_hash_matches_the_runtime_on_every_backend() {
    let _guard = common::lock_and_reset();
    let module = check_sal(DEC_HASH);
    let jit = sal_codegen::jit::compile_module_native(&module).unwrap_or_else(|e| panic!("JIT: {e}"));
    let want: Vec<(i64, Option<i64>)> = (0..7).map(|k| (k, jit.call_i64("entry", &[k]).ok())).collect();
    assert_eq!(want.last().and_then(|w| w.1), Some(7), "JIT reference: {want:?}");
    let wasm = sal_codegen::wasm::compile_module_wasm(&module).unwrap_or_else(|e| panic!("WASM: {e}"));
    if node_available() {
        for &(k, expected) in &want {
            assert_eq!(sal_codegen::wasm::run_wasm_with_runtime(&wasm.bytes, "entry", &[k]).ok(), expected, "WASM host entry({k})");
        }
        let list: Vec<String> = want.iter().map(|w| format!("{}n", w.1.unwrap_or_default())).collect();
        let script = format!("const want = [{}];\nfor (let k = 0; k < want.length; k++) {{ const got = loaded.entry(k); if (got !== want[k]) throw new Error('entry(' + k + ') = ' + got); }}", list.join(", "));
        common::run_node_wasm_with_loader(&wasm.bytes, &wasm.js_loader, false, &script);
    }
    for target in [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Js] {
        assert!(emit(DEC_HASH, target).contains("sal_rt_dec_hash("), "{target:?} must define the Decimal hash helper");
    }
    expect_on(&[EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Js, EmitTarget::Kotlin], DEC_HASH, &want);
}

//! `sal_core::targets` WASM row parity: `analyze_module_targets` accepts a function on WASM
//! exactly when `compile_module_wasm` lowers it (128-bit integers and aggregate `Slice<T>`
//! views included; heap-runtime types never).

use sal_core::targets::TargetId;
use sal_core::{analyze_module_targets, check_module, parse_module};
use sal_native::compile_module_wasm;

const PROBES: &[(&str, &str)] = &[
    ("Int128", "function f(x: Int128) returns Int128\n  effects none\ndo\n  return x + 1\nend\n"),
    ("UInt128", "function f(x: UInt128) returns UInt128\n  effects none\ndo\n  return x * 2\nend\n"),
    ("Slice<Record>", "record P\n  a: Int32\nend\nfunction f(s: Slice<P>) returns Int32\n  effects none\ndo\n  return sliceGet(s, 0).a\nend\n"),
    ("Slice<Choice>", "choice C\n  A(x: Int32)\n  B\nend\nfunction f(s: Slice<C>) returns Int\n  effects none\ndo\n  return sliceLength(s)\nend\n"),
    ("Slice<Array>", "function f(s: Slice<Array<Int32, 2>>) returns Int32\n  effects none\ndo\n  return arrayGet(sliceGet(s, 0), 1)\nend\n"),
    ("Slice<Int128>", "function f(s: Slice<Int128>) returns Int128\n  effects none\ndo\n  return sliceGet(s, 0)\nend\n"),
    ("Secret<Int>", "function f(x: Secret<Int32>) returns Int32\n  effects none\ndo\n  return 0\nend\n"),
    ("decimal", "function f(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return decimalAdd(a, b)\nend\n"),
    ("String", "function f(a: String) returns Int\n  effects none\ndo\n  return stringLength(a)\nend\n"),
    ("Own", "function f(x: Int32) returns Int32\n  effects [alloc]\ndo\n  let b = own(x)\n  return unbox(b)\nend\n"),
];

#[test]
fn checker_wasm_verdicts_match_the_wasm_backend() {
    let mut mismatches = Vec::new();
    for &(probe, src) in PROBES {
        let module = parse_module(src).unwrap_or_else(|e| panic!("{probe}: parse: {e:?}"));
        if let Err(e) = check_module(&module) {
            panic!("{probe}: check: {e:?}");
        }
        let checker = analyze_module_targets(&module).functions["f"].is_compatible(TargetId::Wasm);
        let backend = compile_module_wasm(&module);
        if checker != backend.is_ok() {
            mismatches.push(format!("{probe}: checker {checker} vs backend {:?}", backend.err()));
        }
    }
    assert!(mismatches.is_empty(), "checker / WASM contradictions:\n{}", mismatches.join("\n"));
}

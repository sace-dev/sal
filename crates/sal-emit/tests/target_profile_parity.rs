//! `sal_core::targets` capability-matrix parity: for every probe, `analyze_module_targets`
//! accepts a function on a source target exactly when that target's emitter (`sal-emit`, whose
//! `SAL-MIR` gates read the same rows) emits it, so the checker, `sal-mir`'s target specs and the
//! emitters never contradict each other. Also checks the JS dangerous-key escapes.

use sal_core::targets::TargetId;
use sal_core::{analyze_module_targets, check_module, parse_module};
use sal_emit::{ALL_EMIT_TARGETS, EmitTarget, emit_module};

/// Every source emitter with its capability-matrix row.
const EMITTERS: [(TargetId, EmitTarget); 7] = [
    (TargetId::C11, EmitTarget::C),
    (TargetId::Rust, EmitTarget::Rust),
    (TargetId::Swift, EmitTarget::Swift),
    (TargetId::Kotlin, EmitTarget::Kotlin),
    (TargetId::Js, EmitTarget::Js),
    (TargetId::Wgsl, EmitTarget::Wgsl),
    (TargetId::St, EmitTarget::St),
];

/// `(name, module)`: each module's function `f` exercises one audited capability.
const PROBES: &[(&str, &str)] = &[
    ("int128", "function f(x: Int128) returns Int128\n  effects none\ndo\n  return x + 1\nend\n"),
    ("secret scalar", "function f(x: Secret<Int32>) returns Int32\n  effects none\ndo\n  return 0\nend\n"),
    ("secret() scalar", "function f(x: Int32) returns Int32\n  effects none\ndo\n  let s = secret(x)\n  return 0\nend\n"),
    ("secret record", "record P\n  a: Int32\nend\nfunction f(x: Secret<P>) returns Int32\n  effects none\ndo\n  return 0\nend\n"),
    ("secret String", "function f(x: Secret<String>) returns Int32\n  effects none\ndo\n  return 0\nend\n"),
    ("secret() String", "function f(x: String) returns Int32\n  effects none\ndo\n  let s = secret(x)\n  return 0\nend\n"),
    ("stringEquals", "function f(a: String, b: String) returns Bool\n  effects none\ndo\n  return stringEquals(a, b)\nend\n"),
    ("stringLength", "function f(a: String) returns Int\n  effects none\ndo\n  return stringLength(a)\nend\n"),
    ("stringByteAt", "function f(a: String) returns Int\n  effects none\ndo\n  return stringByteAt(a, 0)\nend\n"),
    ("bytesLength", "function f(b: Bytes) returns Int\n  effects none\ndo\n  return bytesLength(b)\nend\n"),
    ("bytesGet", "function f(b: Bytes) returns Int\n  effects none\ndo\n  return bytesGet(b, 0) as Int\nend\n"),
    ("bytesToString", "function f(b: Bytes) returns Int\n  effects [alloc]\ndo\n  return stringLength(bytesToString(b))\nend\n"),
    ("bytesAppend", "function f(b: Bytes) returns Int\n  effects [alloc]\ndo\n  let d = bytesFromString(\"x\")\n  return bytesAppend(d, b)\nend\n"),
    ("decimalAdd", "function f(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return decimalAdd(a, b)\nend\n"),
    ("decimalFromScaled", "function f(m: Int) returns Int\n  effects none\ndo\n  return decimalScale(decimalFromScaled(m, 2))\nend\n"),
    ("extern", "extern function hostAdd(x: Int32) returns Int32 effects [ffi]\nfunction f(x: Int32) returns Int32\n  effects [ffi]\ndo\n  return hostAdd(x)\nend\n"),
    ("edit Array", "function f(edit xs: Array<Int32, 2>) returns Unit\n  effects none\ndo\n  arraySet(edit xs, 0, 1)\nend\n"),
    ("edit Slice", "function f(edit s: Slice<Int>) returns Unit\n  effects none\ndo\n  sliceSet(edit s, 0, 1)\nend\n"),
    ("edit GenericRec", "record Box<a>\n  v: a\nend\nfunction f(edit b: Box<Int32>) returns Unit\n  effects none\ndo\n  b.v = 1\nend\n"),
    ("edit choice", "choice C\n  A\n  B\nend\nfunction f(edit c: C) returns Unit\n  effects none\ndo\n  c = B\nend\n"),
    ("edit scalar", "function f(edit x: Int32) returns Unit\n  effects none\ndo\n  x = 1\nend\n"),
    ("min/max", "function f(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n  return min(a, b) + max(a, b)\nend\n"),
    ("bit counts", "function f(a: UInt32) returns Int\n  effects none\ndo\n  return popCount(a) + leadingZeros(a) + trailingZeros(a)\nend\n"),
    ("Slice<Record>", "record P\n  a: Int32\nend\nfunction f(s: Slice<P>) returns Int32\n  effects none\ndo\n  return sliceGet(s, 0).a\nend\n"),
    ("hash String", "function f(s: String) returns UInt64\n  effects none\ndo\n  return hash(s)\nend\n"),
    ("Own", "function f(x: Int32) returns Int32\n  effects [alloc]\ndo\n  let b = own(x)\n  return unbox(b)\nend\n"),
];

#[test]
fn checker_verdicts_match_every_source_emitter() {
    assert_eq!(EMITTERS.map(|(_, e)| e), ALL_EMIT_TARGETS);
    let mut mismatches = Vec::new();
    for &(probe, src) in PROBES {
        let module = parse_module(src).unwrap_or_else(|e| panic!("{probe}: parse: {e:?}"));
        if let Err(e) = check_module(&module) {
            panic!("{probe}: check: {e:?}");
        }
        let report = analyze_module_targets(&module);
        let symbol = &report.functions["f"];
        for (target, emit) in EMITTERS {
            let emitted = emit_module(&module, emit);
            if symbol.is_compatible(target) != emitted.is_ok() {
                let emitter = emitted.err().map_or_else(|| "emits".to_string(), |e| e.to_string());
                mismatches.push(format!("{probe} on {}: checker {:?} vs emitter {emitter}", target.label(), symbol.reasons(target)));
            }
        }
    }
    assert!(mismatches.is_empty(), "checker / emitter contradictions:\n{}", mismatches.join("\n"));
}

#[test]
fn audited_contradictions_resolve_in_the_checker() {
    let compat = |src: &str| -> Vec<TargetId> {
        let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e:?}"));
        analyze_module_targets(&module).functions["f"].facts.compatible_targets.clone()
    };
    let probe = |name: &str| PROBES.iter().find(|(n, _)| *n == name).map_or("", |(_, src)| src);
    assert!(compat(probe("int128")).contains(&TargetId::Wasm));
    assert!(compat(probe("Slice<Record>")).contains(&TargetId::Wasm));
    for name in ["secret scalar", "secret() scalar", "secret record", "stringEquals", "stringLength", "stringByteAt"] {
        assert!(compat(probe(name)).contains(&TargetId::C11), "{name}");
    }
    for name in ["secret String", "secret() String"] {
        assert!(!compat(probe(name)).contains(&TargetId::C11), "{name}");
    }
    for name in ["extern", "decimalAdd", "edit Array", "edit Slice", "edit GenericRec", "edit choice"] {
        assert!(compat(probe(name)).contains(&TargetId::Js), "{name}");
    }
    for name in ["edit Array", "edit GenericRec"] {
        assert!(compat(probe(name)).contains(&TargetId::Kotlin), "{name}");
    }
    for name in ["bytesLength", "bytesGet", "bytesToString", "bytesAppend"] {
        let ok = compat(probe(name));
        assert!(!ok.contains(&TargetId::Swift) && !ok.contains(&TargetId::Kotlin), "{name}");
    }
    assert_eq!(compat(probe("Own")), [TargetId::Native, TargetId::Wasm]);
    for name in ["min/max", "bit counts"] {
        assert!(compat(probe(name)).contains(&TargetId::Native), "{name}");
    }
}

#[test]
fn js_never_emits_a_thenable_export_or_a_prototype_key() {
    let src = "record R\n  constructor: Int\n  valueOf: Int\nend\n\
        function then(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n\
        function toString(r: R) returns Int\n  effects none\ndo\n  return r.constructor + r.valueOf\nend\n\
        function mk() returns R\n  effects none\ndo\n  return R(constructor: 1, valueOf: 2)\nend\n";
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e:?}"));
    let js = emit_module(&module, EmitTarget::Js).unwrap_or_else(|e| panic!("emit: {e}"));
    assert!(js.contains("export function sal_then(") && !js.contains("function then("), "{js}");
    assert!(js.contains("export function sal_toString(") && !js.contains("function toString("), "{js}");
    assert!(js.contains("sal_constructor: ") && js.contains(".sal_valueOf"), "{js}");
    assert!(!js.contains(" constructor:") && !js.contains(".constructor") && !js.contains(" valueOf:"), "{js}");
}

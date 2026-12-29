mod common;

use sal_core::{
    CapabilityTier, ModuleTargetReport, SymbolContract, SymbolTargetReport, TargetId,
    TargetIncompatibilityReason as Why, analyze_module_targets, check_module, extract_contract,
    extract_module_contracts, parse_module,
};

fn analyze(src: &str) -> ModuleTargetReport {
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    analyze_module_targets(&module)
}

fn function<'a>(report: &'a ModuleTargetReport, name: &str) -> &'a SymbolTargetReport {
    report.functions.get(name).expect("function report")
}

#[test]
fn pure_32_bit_dsp_function_is_core32_and_runs_everywhere() {
    let report = analyze(
        r"
function mix(dry: Float32, wet: Float32, gain: Float32) returns Float32
  effects none
do
  return dry + (wet - dry) * gain
end
",
    );
    let mix = function(&report, "mix");
    assert_eq!(mix.facts.capability_tier, CapabilityTier::Core32);
    assert_eq!(mix.facts.compatible_targets, TargetId::ALL.to_vec(), "{mix}");
    assert!(!mix.facts.may_alloc && !mix.facts.is_recursive && !mix.facts.uses_decimal);
    assert_eq!(
        mix.to_string(),
        "Native ✓ / WASM ✓ / WASI ✓ / C11 ✓ / Embedded ✓ / Rust ✓ / Swift ✓ / Kotlin ✓ / JS ✓ / WGSL ✓ / SPIR-V ✓ / MSL ✓ / HLSL ✓ / CUDA ✓ / PLC ✓"
    );
}

#[test]
fn decimal_is_core64_and_rejected_only_by_device_targets() {
    let report = analyze(
        r"
record Invoice
  total: Decimal
end

function addFee(amount: Decimal, fee: Decimal) returns Decimal
  effects none
do
  return amount + fee
end

function totalOf(invoice: Invoice) returns Decimal
  effects none
do
  return invoice.total
end
",
    );
    for name in ["addFee", "totalOf"] {
        let symbol = function(&report, name);
        assert_eq!(symbol.facts.capability_tier, CapabilityTier::Core64);
        assert!(symbol.facts.uses_decimal);
        assert_eq!(symbol.facts.compatible_targets, common::CPU_AND_HOSTED.to_vec(), "{symbol}");
        assert!(symbol.reasons(TargetId::Wgsl).contains(&Why::UsesDecimal));
        assert_eq!(symbol.reasons(TargetId::St), [Why::UsesDecimal]);
        assert!(symbol.to_string().ends_with("PLC ✗ (UsesDecimal)"), "{symbol}");
    }
    let invoice = report.types.get("Invoice").expect("type report");
    assert!(!invoice.is_compatible(TargetId::St));
}

#[test]
fn direct_and_mutual_recursion_propagate_to_callers() {
    let report = analyze(
        r"
function countDown(n: Int32) returns Int32
  effects none
do
  if n <= 0
    return 0
  end
  return countDown(n - 1)
end

function isEven(n: Int32) returns Bool
  effects none
do
  if n == 0
    return true
  end
  return isOdd(n - 1)
end

function isOdd(n: Int32) returns Bool
  effects none
do
  if n == 0
    return false
  end
  return isEven(n - 1)
end

function middle(n: Int32) returns Int32
  effects none
do
  return countDown(n)
end

function outer(n: Int32) returns Int32
  effects none
do
  return middle(n)
end
",
    );
    for name in ["countDown", "isEven", "isOdd"] {
        let symbol = function(&report, name);
        assert!(symbol.facts.is_recursive, "{name}");
        for target in [TargetId::Wgsl, TargetId::St] {
            assert!(symbol.reasons(target).contains(&Why::UsesRecursion), "{name}: {symbol}");
        }
        assert!(symbol.is_compatible(TargetId::Native));
        assert!(symbol.is_compatible(TargetId::C11));
    }
    for (caller, callee) in [("middle", "countDown"), ("outer", "middle")] {
        let symbol = function(&report, caller);
        assert!(!symbol.facts.is_recursive);
        for target in [TargetId::Wgsl, TargetId::St] {
            assert_eq!(symbol.reasons(target), [Why::TransitiveCallee(callee.to_string())]);
        }
        assert!(symbol.is_compatible(TargetId::Rust));
    }
}

#[test]
fn heap_use_is_alloc_tier_and_rejected_by_device_targets() {
    let report = analyze(
        r#"
function buildList() returns Int
  effects [alloc]
do
  let items: Int = listNew()
  let _ = listPush(items, 7)
  return listLength(items)
end

function greeting() returns String
  effects none
do
  return "hello"
end

function useList() returns Int
  effects [alloc]
do
  return buildList()
end
"#,
    );
    let build = function(&report, "buildList");
    assert_eq!(build.facts.capability_tier, CapabilityTier::Alloc);
    assert!(build.facts.may_alloc);
    let alloc = Why::UsesEffect("alloc".to_string());
    assert!(build.reasons(TargetId::Wgsl).contains(&alloc));
    assert!(build.reasons(TargetId::St).contains(&alloc));
    assert_eq!(build.facts.compatible_targets, [TargetId::Native, TargetId::Wasm, TargetId::Wasi]);

    let greeting = function(&report, "greeting");
    assert_eq!(greeting.facts.capability_tier, CapabilityTier::Alloc);
    let string = Why::UsesHeapType("String".to_string());
    assert!(greeting.reasons(TargetId::Wgsl).contains(&string));
    assert!(greeting.reasons(TargetId::St).contains(&string));
    assert!(greeting.is_compatible(TargetId::Rust));

    let caller = function(&report, "useList");
    assert_eq!(caller.facts.capability_tier, CapabilityTier::Alloc);
    assert!(caller.is_compatible(TargetId::Wasm), "WASM lowers the callee's heap runtime too");
    assert!(caller.reasons(TargetId::Rust).contains(&Why::TransitiveCallee("buildList".into())));
}

#[test]
fn payload_choice_is_rejected_by_device_targets() {
    let report = analyze(
        r"
choice Shape
  Circle(radius: Float32)
  Blank
end

function radiusOf(shape: Shape) returns Float32
  effects none
do
  match shape
    case Circle(radius)
      return radius
    case Blank
      return 0.0
  end
end

function blank() returns Shape
  effects none
do
  return Blank
end
",
    );
    for name in ["radiusOf", "blank"] {
        let symbol = function(&report, name);
        for target in [TargetId::Wgsl, TargetId::St] {
            assert!(symbol.reasons(target).contains(&Why::UsesPayloadChoice), "{symbol}");
        }
        assert!(symbol.reasons(TargetId::Wgsl).contains(&Why::UsesChoiceOrMatch));
        assert_eq!(symbol.facts.compatible_targets, common::CPU_AND_HOSTED.to_vec(), "{symbol}");
    }
}

#[test]
fn float64_is_core64_and_only_wgsl_rejects_it() {
    let report = analyze(
        r"
function scale(x: Float64) returns Float64
  effects none
do
  return x * 2.0
end
",
    );
    let scale = function(&report, "scale");
    assert_eq!(scale.facts.capability_tier, CapabilityTier::Core64);
    assert!(scale.is_compatible(TargetId::St));
    assert!(scale.is_compatible(TargetId::Wasm));
    assert!(scale.is_compatible(TargetId::Native));
    assert_eq!(
        scale.reasons(TargetId::Wgsl),
        [Why::Uses64BitScalar("Float64".to_string())]
    );
}

#[test]
fn extern_calls_scalar_edits_and_missing_callees_fail_closed() {
    let src = r"
extern function readSensor(channel: Int32) returns Int32 effects [ffi]

function sample() returns Int32
  effects [ffi]
do
  return readSensor(0)
end

function bump(edit value: Int32)
  effects none
do
  value = value + 1
end
";
    let report = analyze(src);
    let sample = function(&report, "sample");
    assert!(sample.facts.uses_ffi);
    assert!(sample.reasons(TargetId::Rust).contains(&Why::TransitiveCallee("readSensor".into())));
    assert!(sample.reasons(TargetId::St).contains(&Why::UsesEffect("ffi".into())));
    assert!(sample.is_compatible(TargetId::C11));
    let extern_fn = function(&report, "readSensor");
    assert!(extern_fn.reasons(TargetId::Rust).contains(&Why::UsesExternFn) && extern_fn.is_compatible(TargetId::Js));

    let bump = function(&report, "bump");
    assert_eq!(bump.reasons(TargetId::Js), [Why::UsesScalarEdit]);
    assert_eq!(bump.reasons(TargetId::Kotlin), [Why::UsesScalarEdit]);
    assert!(bump.is_compatible(TargetId::Wgsl));

    let orphan = parse_module("function lonely() returns Int32\n  effects none\ndo\n  return gone()\nend\n")
        .expect("parse");
    let report = analyze_module_targets(&orphan);
    assert!(function(&report, "lonely").facts.compatible_targets.is_empty());
}

#[test]
fn analysis_is_independent_of_declaration_order() {
    let callee = "function leaf(x: Decimal) returns Decimal\n  effects none\ndo\n  return x\nend\n";
    let caller = "function root(x: Decimal) returns Decimal\n  effects none\ndo\n  return leaf(x)\nend\n";
    let forward = analyze(&format!("{callee}\n{caller}"));
    let backward = analyze(&format!("{caller}\n{callee}"));
    assert_eq!(forward, backward);
}

#[test]
fn v1_payloads_without_additive_fields_still_deserialize() {
    let v1 = r#"{"surface":"function f() returns Int","hash":"abc"}"#;
    let contract: SymbolContract = serde_json::from_str(v1).expect("v1 payload");
    assert!(contract.resource_facts.is_none());
    assert!(contract.target_compat.is_empty());
    assert!(contract.opt_deps.is_empty());
    // Absent fields stay absent, so a v1 payload round-trips byte for byte.
    assert_eq!(serde_json::to_string(&contract).expect("serialize"), v1);
}

#[test]
fn derived_facts_and_opt_deps_never_change_the_semantic_hash() {
    let module = parse_module(
        "function twice(x: Int32) returns Int32\n  effects none\ndo\n  return x * 2\nend\n",
    )
    .expect("parse");
    let plain = extract_contract(&module.items[0]);
    let mut rich = extract_module_contracts(&module).remove(0);
    rich.opt_deps.push("sal:value:inlined".to_string());
    assert_eq!((&rich.surface, &rich.hash), (&plain.surface, &plain.hash));
    let facts = rich.resource_facts.as_ref().expect("facts");
    assert_eq!(facts.capability_tier, CapabilityTier::Core32);
    assert_eq!(rich.target_compat.len(), TargetId::ALL.len());
    let json = serde_json::to_string(&rich).expect("serialize");
    assert_eq!(serde_json::from_str::<SymbolContract>(&json).expect("roundtrip"), rich);
}

#[test]
fn fixed_arrays_lower_everywhere_and_option_result_reject_only_device_targets() {
    let report = analyze(
        "function head(arr: Array<Int32, 4>) returns Int32\n  effects none\ndo\n  return arrayGet(arr, 0)\nend\n\
         function takeOpt(x: Option<Int32>) returns Int32\n  effects none\ndo\n  return 0\nend\n\
         function takeRes(x: Result<Int32, Int32>) returns Int32\n  effects none\ndo\n  return 0\nend\n\
         function peelSecret(x: Secret<Int32>) returns Int32\n  effects none\ndo\n  return 0\nend\n",
    );
    let head = function(&report, "head");
    assert_eq!(head.facts.compatible_targets, TargetId::ALL.to_vec(), "{head}");
    // Monomorphized `Option` / `Result` are payload choices: WGSL and ST reject those.
    for (name, ty) in [("takeOpt", "Option"), ("takeRes", "Result")] {
        let sym = function(&report, name);
        assert_eq!(sym.facts.compatible_targets, common::CPU_AND_HOSTED.to_vec(), "{name}: {sym}");
        assert_eq!(sym.reasons(TargetId::St), [Why::UsesGenericType(ty.to_string())]);
        assert_eq!(sym.reasons(TargetId::Wgsl), [Why::UsesGenericType(ty.to_string())]);
    }
    let secret = function(&report, "peelSecret");
    assert!(secret.is_compatible(TargetId::Native) && secret.is_compatible(TargetId::Wasm));
}

#[test]
fn ffi_effect_and_unknown_types_fail_closed() {
    let report = analyze("function rawFfi() returns Int32\n  effects [ffi]\ndo\n  return 0\nend\n");
    let raw = function(&report, "rawFfi");
    assert!(raw.facts.uses_ffi);
    assert_eq!(raw.reasons(TargetId::St), [Why::UsesEffect("ffi".to_string())]);
    assert_eq!(raw.reasons(TargetId::Wgsl), [Why::UsesEffect("ffi".to_string())]);
    assert!(raw.is_compatible(TargetId::Native) && raw.is_compatible(TargetId::C11));

    let unchecked = parse_module(
        "record Alpha\n  inner: Zebra\nend\n\
         function useWrap(a: Alpha) returns Int32\n  effects none\ndo\n  return 0\nend\n\
         function caller(a: Alpha) returns Int32\n  effects none\ndo\n  return useWrap(a)\nend\n",
    )
    .expect("parse");
    let report = analyze_module_targets(&unchecked);
    for sym in [report.types.get("Alpha").expect("Alpha"), function(&report, "useWrap")] {
        assert!(sym.facts.compatible_targets.is_empty(), "{sym}");
        assert_eq!(sym.reasons(TargetId::Native), [Why::UnknownType("Zebra".to_string())]);
    }
    let caller = function(&report, "caller");
    assert!(caller.facts.compatible_targets.is_empty(), "{caller}");
    assert_eq!(
        caller.reasons(TargetId::Native),
        [Why::UnknownType("Zebra".to_string()), Why::TransitiveCallee("useWrap".to_string())]
    );
}

#[test]
fn out_of_32bit_literals_flag_core64_and_reject_wgsl() {
    let report = analyze(
        "function bigInt() returns Int32\n  effects none\ndo\n  let x = 1000000000000\n  return 0\nend\n\
         function negBig() returns Int32\n  effects none\ndo\n  let x = -2147483649\n  return 0\nend\n\
         function bigFloat() returns Float32\n  effects none\ndo\n  let x = 1.0e100\n  return 0.0\nend\n\
         function edge32() returns Int32\n  effects none\ndo\n  let a: Int32 = -2147483648\n  let b: UInt32 = 4294967295\n  return a\nend\n",
    );
    for name in ["bigInt", "negBig"] {
        let sym = function(&report, name);
        assert_eq!(sym.facts.capability_tier, CapabilityTier::Core64, "{name}");
        assert_eq!(sym.reasons(TargetId::Wgsl), [Why::Uses64BitScalar("Int".to_string())]);
        assert!(sym.is_compatible(TargetId::St) && sym.is_compatible(TargetId::Native));
    }
    let big_float = function(&report, "bigFloat");
    assert_eq!(big_float.facts.capability_tier, CapabilityTier::Core64);
    assert_eq!(big_float.reasons(TargetId::Wgsl), [Why::Uses64BitScalar("Float".to_string())]);
    let edge = function(&report, "edge32");
    assert_eq!(edge.facts.capability_tier, CapabilityTier::Core32);
    assert_eq!(edge.facts.compatible_targets, TargetId::ALL.to_vec(), "{edge}");
}

const P111_32: &str = "\
function bits(x: UInt32, n: UInt32) returns UInt32\n  effects none\ndo\n  return rotateLeft((x << 3) ^ (~x & 255), n) | (x >> 1)\nend\n\
function loops(limit: Int32) returns Int32\n  effects none\ndo\n  var total: Int32 = 0\n  for i in 0..limit\n    if i == 2\n      continue\n    end\n    if i > 6\n      break\n    end\n    total = total + i\n  end\n  return total\nend\n\
function arrays(k: Int32) returns Int32\n  effects none\ndo\n  var xs: Array<Int32, 3> = [k, 2, 3]\n  arraySet(edit xs, 1, k + 1)\n  assert(arrayLength(xs) == 3)\n  return arrayGet(xs, k) + arrayGet(xs, 0)\nend\n\
function pick(c: Bool, k: Int32) returns Int32\n  effects none\ndo\n  let v: Int32 = if c\n    k\n  else\n    0\n  end\n  assertEq(v, v)\n  return v\nend\n\
function grade(k: Int32) returns Int32\n  effects none\ndo\n  return match k\n    case 0\n      1\n    case _\n      2\n  end\nend\n";

#[test]
fn phase_111_features_are_compatible_wherever_their_scalar_tier_is() {
    let report = analyze(P111_32);
    for name in ["bits", "loops", "arrays", "pick"] {
        let sym = function(&report, name);
        assert_eq!(sym.facts.capability_tier, CapabilityTier::Core32, "{name}");
        assert_eq!(sym.facts.compatible_targets, TargetId::ALL.to_vec(), "{name}: {sym}");
    }
    // WGSL lowers no `match`, statement or expression; every other target does.
    let grade = function(&report, "grade");
    assert_eq!(grade.reasons(TargetId::Wgsl), [Why::UsesChoiceOrMatch]);
    assert_eq!(grade.facts.compatible_targets.len(), TargetId::ALL.len() - 5, "{grade}");
    // The same features over `Int` are Core64: only WGSL's 32-bit tier rejects them.
    let wide = analyze("function wide(x: Int) returns Int\n  effects none\ndo\n  var xs = [x, x << 2]\n  for i in 0..2\n    arraySet(edit xs, i, x)\n  end\n  return arrayGet(xs, 1) ^ (if x > 0\n    x\n  else\n    0\n  end)\nend\n");
    let wide = function(&wide, "wide");
    assert_eq!(wide.facts.capability_tier, CapabilityTier::Core64);
    assert_eq!(wide.reasons(TargetId::Wgsl), [Why::Uses64BitScalar("Int".to_string())]);
    assert_eq!(wide.facts.compatible_targets.len(), TargetId::ALL.len() - 4, "{wide}");
}

#[test]
fn test_items_run_on_native_only_and_c11_still_rejects_array_returns() {
    let report = analyze(
        "function mk(k: Int32) returns Array<Int32, 2>\n  effects none\ndo\n  return [k, k]\nend\n\
         test \"mk\"\n  assertEq(arrayGet(mk(1), 0), 1)\nend\n",
    );
    let mk = function(&report, "mk");
    assert_eq!(mk.reasons(TargetId::C11), [Why::UsesFixedArray]);
    assert_eq!(mk.facts.compatible_targets.len(), TargetId::ALL.len() - 2, "{mk}");
    let test = report.tests.get("mk").expect("test report");
    assert_eq!(test.facts.compatible_targets, [TargetId::Native], "{test}");
    assert!(test.reasons(TargetId::Wasm).contains(&Why::PendingLowering("test items".to_string())));
}

#[test]
fn wide_integers_require_a_tier1_backend() {
    for ty in ["Int128", "UInt128"] {
        let report = analyze(&format!("function f(x: {ty}) returns {ty}\n  return x\nend"));
        let f = function(&report, "f");
        for target in [TargetId::Native, TargetId::Wasm, TargetId::Wasi, TargetId::C11, TargetId::Rust] {
            assert!(f.is_compatible(target), "{ty}: {target:?}");
        }
        for target in [TargetId::Embedded, TargetId::Wgsl, TargetId::Spirv, TargetId::Msl, TargetId::Hlsl, TargetId::Cuda, TargetId::St, TargetId::Kotlin, TargetId::Swift, TargetId::Js] {
            assert!(f.reasons(target).contains(&Why::Uses128BitScalar(ty.into())));
        }
    }
}

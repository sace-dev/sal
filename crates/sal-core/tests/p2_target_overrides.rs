use sal_core::{
    Item, SymbolRef, SymbolRefKind, TargetCompat, TargetId, analyze_module_targets, check_module,
    extract_contract, extract_module_contracts, extract_refs, parse_module, pretty_print_module,
    resolve_module_for_target, select_target_body,
};

#[test]
fn parses_and_pretty_prints_default_and_target_overrides_round_trip() {
    let src = "\
function fastMix(x: UInt32) returns UInt32
  effects none
  ensures result == x
default
  return x
target(wasm)
  return x
target(native)
  return x
target(c11)
  return x
end
";
    let module = parse_module(src).expect("parse multi-target fn");
    check_module(&module).expect("typecheck multi-target fn");
    let Item::Fn(f) = &module.items[0] else {
        panic!("expected Fn item");
    };
    assert_eq!(f.target_overrides.len(), 3);
    assert_eq!(f.target_overrides[0].target, TargetId::Wasm);
    assert_eq!(f.target_overrides[1].target, TargetId::Native);
    assert_eq!(f.target_overrides[2].target, TargetId::C11);

    let mut body_count = 0usize;
    f.visit_bodies(|_| body_count += 1);
    assert_eq!(body_count, 4);

    let printed = pretty_print_module(&module);
    assert!(printed.contains("default\n"), "printed:\n{printed}");
    assert!(printed.contains("target(wasm)\n"), "printed:\n{printed}");
    assert!(printed.contains("target(native)\n"), "printed:\n{printed}");
    assert!(printed.contains("target(c)\n"), "printed:\n{printed}");

    let reparsed = parse_module(&printed).expect("reparse pretty output");
    assert_eq!(pretty_print_module(&reparsed), printed);

    // Single-body function remains 100% backward-compatible.
    let single = parse_module("function id(x: Int) returns Int\n  return x\nend\n").expect("single");
    let Item::Fn(sf) = &single.items[0] else { panic!("expected Fn") };
    assert!(sf.target_overrides.is_empty());
    assert!(pretty_print_module(&single).contains("do\n"));

    // `default` with zero target overrides is valid.
    let default_only = parse_module("function onlyDefault(x: Int) returns Int\ndefault\n  return x\nend\n")
        .expect("default only");
    check_module(&default_only).expect("check default only");
}

#[test]
fn rejects_orphan_target_unknown_target_and_duplicate_default() {
    let orphan_start = "function bad(x: UInt32) returns UInt32\ntarget(wasm)\n  return x\nend\n";
    let err = parse_module(orphan_start).expect_err("orphan target at start must fail");
    assert!(err.message.contains("preceding `default`"), "got: {}", err.message);

    // H1 regression: `target(c)` inside `do ... end` or after a statement is a valid SAL function call!
    let valid_call_in_do = "\
function target(c: Int) returns Int
  return c + 1
end

function callerDo(c: Int) returns Int
do
  target(c)
  return c
end

function callerAfterStmt(c: Int) returns Int
  let y = c
  target(c)
  return y
end

function callerInDefault(x: Int) returns Int
default
  target(x)
  return x
target(wasm)
  return x + 1
end
";
    let call_mod = parse_module(valid_call_in_do).expect("target(c) inside do..end must parse");
    check_module(&call_mod).expect("target(c) inside do..end must typecheck");

    let unknown = "function bad(x: UInt32) returns UInt32\ndefault\n  return x\ntarget(gpu)\n  return x\nend\n";
    let err4 = parse_module(unknown).expect_err("unknown target must fail");
    assert!(err4.message.contains("unknown target `gpu`"), "got: {}", err4.message);

    let dup_default = "function bad(x: UInt32) returns UInt32\ndefault\n  return x\ndefault\n  return x\nend\n";
    let err5 = parse_module(dup_default).expect_err("duplicate default must fail");
    assert!(err5.message.contains("duplicate `default`"), "got: {}", err5.message);
}

#[test]
fn contextual_target_and_default_identifiers_still_work() {
    let src = "\
function useNames(target: Int, default: Int) returns Int
  var acc = target + default
  let target2 = acc
  return target2
end

function mutateNames(edit target: Int, edit default: Int) returns Int
  default = default + 1
  target = target + default
  return target
end

function insideOverride(target: Int, default: Int) returns Int
default
  let x = target + default
  return x
target(native)
  let y = default + target
  return y
end
";
    let module = parse_module(src).expect("parse contextual identifiers");
    check_module(&module).expect("check contextual identifiers");
}

#[test]
fn checker_rejects_duplicate_targets_and_invalid_override_bodies() {
    let dup = "\
function f(x: UInt32) returns UInt32
default
  return x
target(wasm)
  return x
target(wasm)
  return x
end
";
    let err = check_module(&parse_module(dup).expect("parse")).expect_err("duplicate wasm");
    assert!(
        err.diagnostics.iter().any(|d| d.message.contains("duplicate `target(wasm)`")),
        "{:?}",
        err.diagnostics
    );

    // `c` and `c11` refer to the same canonical target and must be rejected as duplicates.
    let dup_c = "\
function f(x: UInt32) returns UInt32
default
  return x
target(c)
  return x
target(c11)
  return x
end
";
    let err_c = check_module(&parse_module(dup_c).expect("parse")).expect_err("duplicate c/c11");
    assert!(
        err_c.diagnostics.iter().any(|d| d.message.contains("duplicate `target(c)`")),
        "{:?}",
        err_c.diagnostics
    );

    // Type mismatch in override body rejected.
    let bad_ty = "\
function f(x: UInt32) returns UInt32
default
  return x
target(native)
  return true
end
";
    let err_ty = check_module(&parse_module(bad_ty).expect("parse")).expect_err("bad return type");
    assert!(!err_ty.diagnostics.is_empty());

    // Undeclared effect in override body rejected.
    let bad_eff = "\
function noisy() returns UInt32
  effects [alloc]
  let xs: List<UInt32> = listNew()
  return 1
end

function pureFn(x: UInt32) returns UInt32
  effects none
default
  return x
target(native)
  return noisy()
end
";
    let err_eff = check_module(&parse_module(bad_eff).expect("parse")).expect_err("effect violation");
    assert!(
        err_eff.diagnostics.iter().any(|d| d.message.contains("alloc")),
        "{:?}",
        err_eff.diagnostics
    );

    // Missing return path in override rejected.
    let missing_ret = "\
function f(x: UInt32) returns UInt32
default
  return x
target(wasm)
  let y = x + 1
end
";
    let err_ret = check_module(&parse_module(missing_ret).expect("parse")).expect_err("missing ret");
    assert!(
        err_ret.diagnostics.iter().any(|d| d.message.contains("target(wasm)")),
        "{:?}",
        err_ret.diagnostics
    );

    // Locals from `default` must not leak into `target(...)`.
    let leaked_local = "\
function f(x: UInt32) returns UInt32
default
  let onlyDefault = x
  return onlyDefault
target(wasm)
  return onlyDefault
end
";
    let err_leak = check_module(&parse_module(leaked_local).expect("parse")).expect_err("leaked local");
    assert!(
        err_leak.diagnostics.iter().any(|d| d.message.contains("onlyDefault")),
        "{:?}",
        err_leak.diagnostics
    );
}

#[test]
fn target_compat_uses_selected_override_per_target() {
    // `default` uses Int64 (incompatible with WGSL), while `target(wgsl)` stays 32-bit portable.
    let src = "\
function portableOrGpu(x: UInt32) returns UInt32
default
  let wide: Int64 = x as Int64
  return (wide & 255) as UInt32
target(wgsl)
  return x & 255
end

function caller(x: UInt32) returns UInt32
  return portableOrGpu(x)
end
";
    let module = parse_module(src).expect("parse");
    check_module(&module).expect("check");
    let report = analyze_module_targets(&module);
    let fn_rep = report.functions.get("portableOrGpu").expect("fn report");
    assert_eq!(fn_rep.targets.get(&TargetId::Wgsl), Some(&TargetCompat::Compatible));
    assert_eq!(fn_rep.targets.get(&TargetId::Native), Some(&TargetCompat::Compatible));
    assert_eq!(fn_rep.facts.capability_tier, sal_core::CapabilityTier::Core64);
    assert_eq!(
        fn_rep.target_facts.get(&TargetId::Wgsl).map(|f| f.capability_tier),
        Some(sal_core::CapabilityTier::Core32),
        "H3: per-target ResourceFacts for WGSL must reflect the 32-bit override"
    );
    let caller_rep = report.functions.get("caller").expect("caller report");
    assert_eq!(caller_rep.targets.get(&TargetId::Wgsl), Some(&TargetCompat::Compatible));

    // `extract_module_contracts` reflects both per-target compatibility and per-target ResourceFacts.
    let contracts = extract_module_contracts(&module);
    assert_eq!(contracts[0].target_compat.get(&TargetId::Wgsl), Some(&TargetCompat::Compatible));
    assert_eq!(
        contracts[0].target_resource_facts.get(&TargetId::Wgsl).map(|f| f.capability_tier),
        Some(sal_core::CapabilityTier::Core32)
    );
    assert!(contracts[0]
        .resource_facts
        .as_ref()
        .is_some_and(|rf| rf.compatible_targets.contains(&TargetId::Wgsl)));

    // H3: default is recursive, while `target(wasm)` is iterative/non-recursive -> per-target Wasm facts reflect is_recursive == false.
    let rec_override_src = "\
function countDown(n: UInt32) returns UInt32
  effects none
default
  if n == 0
    return 0
  end
  return countDown(n - 1)
target(wasm)
  return 0
end
";
    let rec_mod = parse_module(rec_override_src).expect("parse rec override");
    check_module(&rec_mod).expect("check rec override");
    let rec_contracts = extract_module_contracts(&rec_mod);
    let cd = &rec_contracts[0];
    assert!(cd.resource_facts.as_ref().is_some_and(|rf| rf.is_recursive));
    assert!(
        cd.target_resource_facts.get(&TargetId::Wasm).is_some_and(|rf| !rf.is_recursive),
        "H3: target(wasm) non-recursive override must have is_recursive=false in target_resource_facts"
    );

    // Conversely, an override that uses a feature forbidden on THAT target makes only that target incompatible.
    let bad_wgsl_src = "\
function badGpuOverride(x: UInt32) returns UInt32
default
  return x & 255
target(wgsl)
  let wide: Int64 = x as Int64
  return (wide & 255) as UInt32
end
";
    let bad_mod = parse_module(bad_wgsl_src).expect("parse bad wgsl");
    check_module(&bad_mod).expect("typecheck bad wgsl");
    let bad_rep = analyze_module_targets(&bad_mod);
    let bad_fn = bad_rep.functions.get("badGpuOverride").expect("bad fn report");
    assert!(matches!(bad_fn.targets.get(&TargetId::Wgsl), Some(TargetCompat::Incompatible(_))));
    assert_eq!(bad_fn.targets.get(&TargetId::Native), Some(&TargetCompat::Compatible));
    assert_eq!(bad_fn.targets.get(&TargetId::Wasm), Some(&TargetCompat::Compatible));
}

#[test]
fn contract_hash_is_invariant_and_refs_and_selection_cover_overrides() {
    let base_src = "\
function helperDefault(x: UInt32) returns UInt32
  return x
end
function helperNative(x: UInt32) returns UInt32
  return x
end
function mix(x: UInt32) returns UInt32
  effects none
  ensures result == x
  return helperDefault(x)
end
";
    let ov_src = "\
function helperDefault(x: UInt32) returns UInt32
  return x
end
function helperNative(x: UInt32) returns UInt32
  return x
end
function mix(x: UInt32) returns UInt32
  effects none
  ensures result == x
default
  return helperDefault(x)
target(native)
  return helperNative(x)
end
";
    let base_mod = parse_module(base_src).expect("parse base");
    let ov_mod = parse_module(ov_src).expect("parse ov");
    check_module(&base_mod).expect("check base");
    check_module(&ov_mod).expect("check ov");

    // Shared signature/contract hash must be identical with or without overrides.
    let base_contract = extract_contract(&base_mod.items[2]);
    let ov_contract = extract_contract(&ov_mod.items[2]);
    assert_eq!(base_contract.hash, ov_contract.hash);
    assert_eq!(base_contract.surface, ov_contract.surface);

    // Outgoing symbol refs must include callees inside `target(...)` overrides.
    let refs = extract_refs(&ov_mod.items[2]);
    assert!(refs.contains(&SymbolRef { name: "helperDefault".to_string(), kind: SymbolRefKind::Calls }));
    assert!(refs.contains(&SymbolRef { name: "helperNative".to_string(), kind: SymbolRefKind::Calls }));

    // `select_target_body` and `resolve_module_for_target` pick the right body.
    let Item::Fn(mix_fn) = &ov_mod.items[2] else { panic!("expected Fn") };
    assert_eq!(select_target_body(mix_fn, TargetId::Native), mix_fn.target_overrides[0].body.as_slice());
    assert_eq!(select_target_body(mix_fn, TargetId::Wasm), mix_fn.body.as_slice());

    let native_resolved = resolve_module_for_target(&ov_mod, TargetId::Native);
    let Item::Fn(native_mix) = &native_resolved.items[2] else { panic!("expected Fn") };
    assert!(native_mix.target_overrides.is_empty());
    assert_eq!(native_mix.body, mix_fn.target_overrides[0].body);

    let wasm_resolved = resolve_module_for_target(&ov_mod, TargetId::Wasm);
    let Item::Fn(wasm_mix) = &wasm_resolved.items[2] else { panic!("expected Fn") };
    assert!(wasm_mix.target_overrides.is_empty());
    assert_eq!(wasm_mix.body, mix_fn.body);
}

#[test]
fn selfhost_six_new_targets_parse_check_and_reject_duplicates() {
    let src = "\
function stepWasi(x: Int32) returns Int32 do return x + 1 end
function stepSpirv(x: Int32) returns Int32 do return x + 2 end
function compute(x: Int32) returns Int32
default
  return x
target(wasi)
  let y = stepWasi(x)
  return y
target(embedded)
  return x + 3
target(spirv)
  let z = stepSpirv(x)
  return z
target(msl)
  return x + 4
target(hlsl)
  return x + 5
target(cuda)
  return x + 6
end
";
    let m = parse_module(src).expect("parse 6 new target overrides");
    check_module(&m).expect("check 6 new target overrides");
    let printed = pretty_print_module(&m);
    let Item::Fn(f) = &m.items[2] else { panic!("expected Fn") };
    let expected = [
        (TargetId::Wasi, "wasi", "WASI"), (TargetId::Embedded, "embedded", "Embedded"),
        (TargetId::Spirv, "spirv", "SPIR-V"), (TargetId::Msl, "msl", "MSL"),
        (TargetId::Hlsl, "hlsl", "HLSL"), (TargetId::Cuda, "cuda", "CUDA"),
    ];
    assert_eq!(f.target_overrides.len(), expected.len());
    for (idx, (id, kw, label)) in expected.into_iter().enumerate() {
        assert!(printed.contains(&format!("target({kw})\n")), "missing target({kw})");
        assert_eq!((f.target_overrides[idx].target, id.keyword(), TargetId::parse_keyword(kw), id.label()), (id, kw, Some(id), label));
    }
    for kw in [
        "native", "wasm", "wasi", "c", "c11", "embedded", "rust", "swift", "kotlin", "js", "st",
        "wgsl", "glsl", "spirv", "msl", "hlsl", "cuda", "darwin", "ios", "linux", "android", "windows",
    ] {
        assert!(TargetId::parse_keyword(kw).is_some(), "missing keyword {kw}");
    }
    assert_eq!(TargetId::parse_keyword("ts-dts"), None);
    assert_eq!(select_target_body(f, TargetId::Wasi), f.target_overrides[0].body.as_slice());
    assert_eq!(select_target_body(f, TargetId::Spirv), f.target_overrides[2].body.as_slice());
    let resolved_spirv = resolve_module_for_target(&m, TargetId::Spirv);
    let Item::Fn(rf) = &resolved_spirv.items[2] else { panic!("expected Fn") };
    assert!(rf.target_overrides.is_empty() && rf.body == f.target_overrides[2].body);

    let dup = "function dup(x: Int32) returns Int32\ndefault\n  return x\ntarget(wasi)\n  return x + 1\ntarget(wasi)\n  return x + 2\ntarget(spirv)\n  return x + 3\ntarget(spirv)\n  return x + 4\nend\n";
    let err = check_module(&parse_module(dup).expect("parse dup")).expect_err("dup must fail");
    assert!(err.diagnostics.iter().any(|d| d.message.contains("duplicate `target(wasi)`")));
    assert!(err.diagnostics.iter().any(|d| d.message.contains("duplicate `target(spirv)`")));
}

//! Wave 4B stack promotion end to end: functions that box, build and unbox only local `Own<T>`
//! values and fixed-count `List` / `Bytes` buffers compile, under `--release` / `--size` /
//! `--proofs`, to LLVM IR declaring no `sal_rt_*` symbol at all (the objects link and run with
//! no `libsal_rt.a`) and to WebAssembly modules with no heap runtime (no import, no heap
//! global, no heap helper), and every case returns or traps exactly as the unpromoted Cranelift
//! JIT does. A plain (dev) WASM build keeps the heap: the pass never runs there. Escaping boxes,
//! loop-built lists and `Secret<Own<T>>` keep their heap runtime (and its scrub) and still agree
//! with the JIT.

mod common;

use common::native::{NativeOutcome, c_harness, fn_ir_body, link_object, run_native_case};
use common::{TempDir, check_sal, lock_and_reset, node_available};
use sal_core::ast::Module;
use sal_mir::elide::{PlainLowering, elide_proved_for_target};
use sal_mir::opt::link_proved_thin;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::stack_promo::{promote_stack_locals, promote_stack_locals_except};
use std::collections::BTreeSet;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::wasm::proofs::proved_report;
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{
    JitError, LlvmBuildOptions, LlvmOptLevel, WasmBuildOptions, WasmError, compile_module_llvm_object, compile_module_native,
    compile_module_wasm_with_options,
};

const PROMOTED_SAL: &str = "record Pt\n  x: Int\n  y: Int\nend\n\
function ownLocal(a: Int) returns Int effects [alloc]\ndo\n  let b = own(Pt(x: a, y: a + 1))\n  let p = unbox(b)\n  return p.x + p.y\nend\n\
function takeLocal(a: Int) returns Int effects [alloc]\ndo\n  var b = own(Pt(x: a, y: 2))\n  if a > 3\n    b = own(Pt(x: 1, y: a))\n  end\n  let p = unbox(take b)\n  return p.x * p.y\nend\n\
function copyLocal(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  let c = b\n  return unbox(c) + unbox(b)\nend\n\
function listLocal(a: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, a)\n  listPush(l, a + 1)\n  listPush(l, a + 2)\n  return listGet(l, 0) + listGet(l, 2) + listLength(l)\nend\n\
function listLoop(i: Int, v: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, 10)\n  listPush(l, 20)\n  listSet(l, i, v)\n  var s = 0\n  for k in 0..listLength(l)\n    s = s + listGet(l, k)\n  end\n  return s + listGet(l, i)\nend\n\
function bytesLocal(a: Int) returns Int effects [alloc]\ndo\n  var b = bytesNew()\n  bytesPush(b, 7 as UInt8)\n  bytesPush(b, 9 as UInt8)\n  bytesSet(b, 0, 5 as UInt8)\n  return a + (bytesGet(b, 1) as Int) + (bytesGet(b, 0) as Int) + bytesLength(b)\nend\n";

/// Values, an overflow inside a promoted box, in-bounds and out-of-bounds (silent) sets, and
/// out-of-bounds reads that must trap like the runtime's `TrapCode::Bounds`.
const PROMOTED_CASES: &[(&str, &[i64])] = &[
    ("ownLocal", &[5]), ("ownLocal", &[i64::MAX]), ("takeLocal", &[2]), ("takeLocal", &[7]), ("copyLocal", &[21]),
    ("listLocal", &[1]), ("listLocal", &[i64::MAX]), ("listLoop", &[0, 5]), ("listLoop", &[1, -3]), ("listLoop", &[2, 9]),
    ("listLoop", &[-1, 4]), ("bytesLocal", &[3]),
];

const ESCAPING_SAL: &str = "function useOwn(b: Own<Int>) returns Int\ndo\n  return unbox(b)\nend\n\
function passed(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  return useOwn(b) + 1\nend\n\
function loopPush(n: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  for k in 0..n\n    listPush(l, k)\n  end\n  return listLength(l)\nend\n\
function midGet(i: Int) returns Int effects [alloc]\ndo\n  var l: List<Int> = listNew()\n  listPush(l, 1)\n  let x = listGet(l, i)\n  listPush(l, 2)\n  return x + listLength(l)\nend\n";

const ESCAPING_CASES: &[(&str, &[i64])] = &[("passed", &[41]), ("loopPush", &[100]), ("loopPush", &[0]), ("midGet", &[0]), ("midGet", &[1])];
const SECRET_SAL: &str = "function secretOwn(a: Int) returns Int effects [alloc]\ndo\n  let s: Secret<Own<Int>> = secret(own(a))\n  return 1\nend\n";

fn jit_outcomes(module: &Module, cases: &[(&str, &[i64])]) -> Vec<NativeOutcome> {
    let jit = compile_module_native(module).unwrap_or_else(|e| panic!("Cranelift JIT: {e}"));
    let run = |&(name, args): &(&str, &[i64])| {
        let _guard = lock_and_reset();
        match jit.call_i64(name, args) {
            Ok(v) => NativeOutcome::Value(v),
            Err(JitError::RuntimeTrap { .. }) => NativeOutcome::Trap,
            Err(e) => panic!("JIT {name}{args:?}: {e}"),
        }
    };
    cases.iter().map(run).collect()
}

fn release(opt: LlvmOptLevel) -> LlvmBuildOptions {
    LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }
}

/// The three optimizing WASM profiles that run the pass.
fn wasm_profiles() -> [(&'static str, WasmBuildOptions); 3] {
    [
        ("release", WasmBuildOptions { release: true, ..WasmBuildOptions::default() }),
        ("size", WasmBuildOptions { opt_size: true, ..WasmBuildOptions::default() }),
        ("proofs", WasmBuildOptions { proved_facts: Some(ProvedFacts::default()), ..WasmBuildOptions::default() }),
    ]
}

/// `(imports, globals)` vector counts of a WebAssembly 1.0 binary (sections 2 and 6).
fn import_and_global_counts(bytes: &[u8]) -> (u32, u32) {
    let uleb = |pos: &mut usize| {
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
    };
    let (mut pos, mut counts) = (8usize, (0, 0));
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = uleb(&mut pos) as usize;
        let mut at = pos;
        match id {
            2 => counts.0 = uleb(&mut at),
            6 => counts.1 = uleb(&mut at),
            _ => {}
        }
        pos += len;
    }
    counts
}

/// Only `$sp` and `$top`: a module with any heap use adds the allocator / handle-table globals.
const STACK_GLOBALS: u32 = 2;

// @sace-calls release
#[test]
fn release_llvm_ir_declares_no_heap_runtime() {
    let module = check_sal(PROMOTED_SAL);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let (ir, _) = emit_module_llvm_ir_with(&module, &release(opt)).unwrap_or_else(|e| panic!("{opt:?}: {e}"));
        let rt: Vec<&str> = ir.lines().filter(|l| l.contains("sal_rt_")).collect();
        assert!(rt.is_empty(), "{opt:?}: promoted module still references the runtime:\n{}", rt.join("\n"));
        for gone in ["sal_rt_own_", "sal_rt_list_", "sal_rt_bytes_", "sal_rt_handle_release"] {
            assert!(!ir.contains(gone), "{opt:?}: `{gone}` survived promotion");
        }
    }
}

// @sace-calls wasm_profiles
// @sace-calls import_and_global_counts
#[test]
fn optimizing_wasm_profiles_strip_the_heap_runtime() {
    let module = check_sal(PROMOTED_SAL);
    let dev = compile_module_wasm_with_options(&module, WasmBuildOptions::default()).unwrap_or_else(|e| panic!("dev: {e}"));
    let (_, dev_globals) = import_and_global_counts(&dev.bytes);
    assert!(dev_globals > STACK_GLOBALS, "a dev build never runs the pass and keeps its heap ({dev_globals} globals)");
    for (label, opts) in wasm_profiles() {
        let art = compile_module_wasm_with_options(&module, opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        let (imports, globals) = import_and_global_counts(&art.bytes);
        eprintln!("{label}: {} bytes (dev {} bytes)", art.bytes.len(), dev.bytes.len());
        assert_eq!((imports, globals), (0, STACK_GLOBALS), "{label}: heap runtime survived promotion");
        assert!(art.bytes.len() * 2 < dev.bytes.len(), "{label}: {} bytes vs dev {}", art.bytes.len(), dev.bytes.len());
        for marker in ["TextDecoder", "readBytes", "__sal_js_bytes"] {
            assert!(!art.js_loader.contains(marker), "{label}: loader carries heap marshaling `{marker}`");
        }
    }
}

// @sace-calls release
/// LLVM `-O3` / `-Oz` objects of `module`, linked with or without `libsal_rt.a`, return or trap
/// exactly like `want` on every case.
fn assert_llvm_matches(label: &str, module: &Module, cases: &[(&str, &[i64])], want: &[NativeOutcome], with_rt: bool) {
    if find_clang().is_none() {
        eprintln!("skipping `{label}` LLVM execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let c_main = c_harness(cases, false);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let art = compile_module_llvm_object(module, &release(opt)).unwrap_or_else(|e| panic!("{label} {opt:?}: {e}"));
        assert_eq!(art.needs_sal_runtime(), with_rt, "{label} {opt:?}: object runtime dependency");
        let exe = link_object(dir.path(), &format!("{opt:?}"), &art.object_bytes, &c_main, with_rt);
        for (idx, ((name, args), want)) in cases.iter().zip(want).enumerate() {
            assert_eq!(run_native_case(&exe, idx), *want, "{label} {opt:?} {name}{args:?} diverged from the JIT");
        }
    }
}

// @sace-calls wasm_profiles
/// Every optimizing WASM profile of `module` returns or traps exactly like `want`.
fn assert_wasm_matches(label: &str, module: &Module, cases: &[(&str, &[i64])], want: &[NativeOutcome]) {
    if !node_available() {
        eprintln!("skipping `{label}` WASM execution: node not found");
        return;
    }
    for (profile, opts) in wasm_profiles() {
        let art = compile_module_wasm_with_options(module, opts).unwrap_or_else(|e| panic!("{label} {profile}: {e}"));
        for ((name, args), want) in cases.iter().zip(want) {
            let got = match run_wasm_with_runtime(&art.bytes, name, args) {
                Ok(v) => NativeOutcome::Value(v),
                Err(WasmError::Trap { .. }) => NativeOutcome::Trap,
                Err(e) => panic!("{label} {profile} {name}{args:?}: {e}"),
            };
            assert_eq!(got, *want, "{label} {profile} {name}{args:?} diverged from the JIT");
        }
    }
}

// @sace-calls jit_outcomes
// @sace-calls assert_llvm_matches
// @sace-calls assert_wasm_matches
#[test]
fn promoted_builds_match_the_jit_bit_for_bit() {
    let module = check_sal(PROMOTED_SAL);
    let want = jit_outcomes(&module, PROMOTED_CASES);
    let expected = [
        NativeOutcome::Value(11), NativeOutcome::Trap, NativeOutcome::Value(4), NativeOutcome::Value(7),
        NativeOutcome::Value(42), NativeOutcome::Value(7), NativeOutcome::Trap, NativeOutcome::Value(30),
        NativeOutcome::Value(4), NativeOutcome::Trap, NativeOutcome::Trap, NativeOutcome::Value(19),
    ];
    assert_eq!(want, expected, "JIT reference outcomes");
    assert_llvm_matches("wave4b_promoted", &module, PROMOTED_CASES, &want, false);
    assert_wasm_matches("wave4b_promoted", &module, PROMOTED_CASES, &want);
}

// @sace-calls release
// @sace-calls wasm_profiles
// @sace-calls import_and_global_counts
// @sace-calls jit_outcomes
// @sace-calls assert_llvm_matches
// @sace-calls assert_wasm_matches
#[test]
fn escaping_and_unbounded_values_keep_the_heap_and_agree() {
    let module = check_sal(ESCAPING_SAL);
    let (ir, _) = emit_module_llvm_ir_with(&module, &release(LlvmOptLevel::O3)).unwrap_or_else(|e| panic!("{e}"));
    assert!(ir.contains("sal_rt_own_new"), "the box passed to `useOwn` stays on the heap");
    assert!(ir.contains("sal_rt_list_new"), "loop-built and mid-build-read lists stay on the heap");
    for (label, opts) in wasm_profiles() {
        let art = compile_module_wasm_with_options(&module, opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert!(import_and_global_counts(&art.bytes).1 > STACK_GLOBALS, "{label}: escaping values need the heap runtime");
    }
    let want = jit_outcomes(&module, ESCAPING_CASES);
    let expected = [NativeOutcome::Value(42), NativeOutcome::Value(100), NativeOutcome::Value(0), NativeOutcome::Value(3), NativeOutcome::Trap];
    assert_eq!(want, expected, "JIT reference outcomes");
    assert_llvm_matches("wave4b_escaping", &module, ESCAPING_CASES, &want, true);
    assert_wasm_matches("wave4b_escaping", &module, ESCAPING_CASES, &want);
}

// @sace-calls release
// @sace-calls wasm_profiles
// @sace-calls import_and_global_counts
// @sace-calls jit_outcomes
// @sace-calls assert_llvm_matches
// @sace-calls assert_wasm_matches
#[test]
fn secret_boxes_are_never_promoted_and_still_scrub() {
    let module = check_sal(SECRET_SAL);
    for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
        let (ir, _) = emit_module_llvm_ir_with(&module, &release(opt)).unwrap_or_else(|e| panic!("{e}"));
        assert!(ir.contains("call void @\"sal_rt_own_scrub\""), "{opt:?}: the secret box must still be scrubbed");
        assert!(ir.contains("sal_rt_own_new"), "{opt:?}: the secret box stays a heap box");
    }
    for (label, opts) in wasm_profiles() {
        let art = compile_module_wasm_with_options(&module, opts).unwrap_or_else(|e| panic!("{label}: {e}"));
        assert!(import_and_global_counts(&art.bytes).1 > STACK_GLOBALS, "{label}: the secret box keeps its scrubbing heap");
    }
    let cases: &[(&str, &[i64])] = &[("secretOwn", &[5])];
    let want = jit_outcomes(&module, cases);
    assert_eq!(want, [NativeOutcome::Value(1)]);
    assert_llvm_matches("wave4b_secret", &module, cases, &want, true);
    assert_wasm_matches("wave4b_secret", &module, cases, &want);
}

/// Two `--proofs` functions building local `List` / `Bytes` buffers (honest under their
/// `requires`) next to an unproved function boxing and listing only locally.
const MIXED_SAL: &str = "function provedList(a: Int) returns Int effects [alloc]\nrequires a >= 0 and a <= 100\ndo\n  var l: List<Int> = listNew()\n  listPush(l, a)\n  listPush(l, a + 1)\n  return listGet(l, 1)\nend\n\
function provedBytes(a: Int) returns Int effects [alloc]\nrequires a >= 0 and a <= 100\ndo\n  var b = bytesNew()\n  bytesPush(b, 7 as UInt8)\n  bytesPush(b, 9 as UInt8)\n  return a + (bytesGet(b, 1) as Int)\nend\n\
function plainOwn(a: Int) returns Int effects [alloc]\ndo\n  let b = own(a)\n  var l: List<Int> = listNew()\n  listPush(l, 3)\n  return unbox(b) + listGet(l, 0)\nend\n";

const PROVED_FNS: [&str; 2] = ["provedList", "provedBytes"];

/// Certified facts for every site of the [`PROVED_FNS`] (none for `plainOwn`).
fn mixed_facts(module: &Module) -> ProvedFacts {
    // `plainOwn` boxes an `Own`, which FIR skips: lower the rest.
    let spec = sal_mir::spec::lower_module_to_spec_mir(module, None).unwrap_or_else(|e| panic!("spec: {e}"));
    let (fir, _) = sal_mir::fir::lower_spec_to_fir_partial(&spec);
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| PROVED_FNS.contains(&f.name.as_str())) {
        let elide_sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    assert_eq!(out.functions.len(), PROVED_FNS.len(), "FIR 3.2 lowers both proved List / Bytes functions");
    out
}

/// `true` when `lines` report certified body checks for `name` (and no misalignment).
fn has_body_checks(lines: &[String], name: &str) -> bool {
    let prefix = format!("{name}: ");
    lines.iter().any(|l| l.starts_with(&prefix) && l.contains("body check(s)"))
        && !lines.iter().any(|l| l.starts_with(&prefix) && l.contains("do not match"))
}

// @sace-calls mixed_facts
// @sace-calls has_body_checks
// @sace-calls release
#[test]
fn proved_list_bytes_keep_body_elisions_while_unproved_locals_promote() {
    let module = check_sal(MIXED_SAL);
    let facts = mixed_facts(&module);

    // The guard is load-bearing: promoting the certified bodies too breaks their alignment.
    let resolved = sal_core::resolve_module_for_target_cow(&module, sal_core::TargetId::Wasm);
    let mut el = elide_proved_for_target(&resolved, sal_core::TargetId::Wasm, &facts, None, false);
    let certified: BTreeSet<String> = el.certs.keys().cloned().collect();
    assert!(PROVED_FNS.iter().all(|f| certified.contains(*f)), "both proved functions carry a body certificate: {certified:?}");
    let lowered = sal_mir::mir::lower_module_to_mir(&el.module, None).unwrap_or_else(|e| panic!("mir: {e}"));
    let mut unguarded = lowered.clone();
    promote_stack_locals(&mut unguarded);
    let (link, _) = link_proved_thin(&mut unguarded, &mut el, None, &mut PlainLowering).unwrap_or_else(|e| panic!("link: {e}"));
    assert!(PROVED_FNS.iter().any(|f| !has_body_checks(&link.lines, f)), "unguarded promotion should misalign: {:?}", link.lines);

    // The skip set keeps the proved bodies as lowered and still promotes `plainOwn` whole.
    let mut guarded = lowered;
    let report = promote_stack_locals_except(&mut guarded, &certified);
    assert!(!report.rolled_back, "{report:?}");
    let promoted = |names: &[String]| names.iter().filter(|n| n.starts_with("plainOwn::")).count();
    assert_eq!((promoted(&report.own), promoted(&report.buffers)), (1, 1), "plainOwn's box and list promote: {report:?}");
    assert!(report.own.iter().chain(&report.buffers).all(|n| n.starts_with("plainOwn::")), "{report:?}");

    // WASM `--proofs`: the report keeps every certified body elision.
    let (_, lines) = proved_report(&module, &facts, None, false).unwrap_or_else(|e| panic!("report: {e}"));
    for f in PROVED_FNS {
        assert!(has_body_checks(&lines, f), "WASM --proofs lost `{f}`'s body elisions: {lines:?}");
    }

    // LLVM `--proofs`: same elisions; `plainOwn` is heap-free, the proved bodies keep the runtime.
    let opts = LlvmBuildOptions { proved_facts: Some(facts.clone()), ..release(LlvmOptLevel::O3) };
    let (ir, lines) = emit_module_llvm_ir_with(&module, &opts).unwrap_or_else(|e| panic!("llvm: {e}"));
    for f in PROVED_FNS {
        assert!(has_body_checks(&lines, f), "LLVM --proofs lost `{f}`'s body elisions: {lines:?}");
    }
    assert!(!fn_ir_body(&ir, "plainOwn").contains("sal_rt_"), "plainOwn must be promoted:\n{}", fn_ir_body(&ir, "plainOwn"));
    assert!(fn_ir_body(&ir, "provedList").contains("sal_rt_list_"), "provedList keeps its heap list");
    assert!(fn_ir_body(&ir, "provedBytes").contains("sal_rt_bytes_"), "provedBytes keeps its heap bytes");

    // Both builds still compute exactly what the JIT does.
    let cases: &[(&str, &[i64])] = &[("provedList", &[5]), ("provedBytes", &[5]), ("plainOwn", &[4])];
    let want = jit_outcomes(&module, cases);
    assert_eq!(want, [NativeOutcome::Value(6), NativeOutcome::Value(14), NativeOutcome::Value(7)]);
    if node_available() {
        let wasm = WasmBuildOptions { proved_facts: Some(facts), ..WasmBuildOptions::default() };
        let art = compile_module_wasm_with_options(&module, wasm).unwrap_or_else(|e| panic!("wasm: {e}"));
        for ((name, args), want) in cases.iter().zip(&want) {
            let got = run_wasm_with_runtime(&art.bytes, name, args).unwrap_or_else(|e| panic!("{name}: {e}"));
            assert_eq!(NativeOutcome::Value(got), *want, "WASM --proofs {name}{args:?}");
        }
    }
}

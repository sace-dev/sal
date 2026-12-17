//! Wave 4D constant / policy specialization on the release backends: an internal multi-mode
//! policy helper called with constant mode / flag / level arguments is cloned per constant set
//! with its dead branches stripped, which shrinks the LLVM IR and the `--release` / `--size` /
//! `--proofs` `.wasm`, while every result stays bit-identical to the unspecialized Cranelift
//! JIT and plain WASM builds. Exported entries keep their ABI and reachable traps still trap.

mod common;

use common::native::{ParityCase, ParityExp, fn_ir_body, fn_ir_exact, run_llvm_o3_oz_cases};
use common::{check_sal, lock_and_reset, node_available};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_module_to_fir;
use sal_native::llvm::emit_module_llvm_ir_with;
use sal_native::wasm::{compile_module_wasm_for_entries_with_options, run_wasm_with_runtime};
use sal_native::{JitError, LlvmBuildOptions, WasmArtifact, WasmBuildOptions, WasmError, compile_module_native, emit_module_llvm_ir};

const SRC: &str = "choice Mode\n  Fast\n  Safe\n  Compat\nend\n\
function policy(x: Int, mode: Mode, strict: Bool, level: Int) returns Int\ndo\n  var out = x\n  match mode\n    case Fast\n      out = x * 2 + 1\n    case Safe\n      if x < 0\n        out = 0 - x\n      end\n      out = out / 3 + 7\n    case Compat\n      for i in 0..4\n        out = out * 3 - i\n      end\n  end\n  if strict\n    if out > 1000000\n      out = 1000000\n    end\n    out = out % 9973\n  end\n  if level == 2\n    out = out + level * 11\n  end\n  if level == 3\n    out = out * 7 - 5\n  end\n  return out\nend\n\
function divide(x: Int, d: Int, checked: Bool) returns Int\ndo\n  if checked\n    return x / d\n  end\n  return x\nend\n\
function runFast(x: Int) returns Int\ndo\n  return policy(x + 1, Fast, false, 0)\nend\n\
function runSafe(x: Int) returns Int\ndo\n  return policy(x, Safe, true, 3) + policy(x, Fast, false, 0)\nend\n\
function trapRun(x: Int) returns Int\ndo\n  return divide(x, 0, true)\nend\n\
function safeRun(x: Int) returns Int\ndo\n  return divide(x, 0, false)\nend\n";

const ENTRIES: &[&str] = &["runFast", "runSafe", "trapRun", "safeRun"];
const VALUE_FNS: &[&str] = &["runFast", "runSafe", "safeRun"];
const ARGS: &[[i64; 1]] = &[[-7], [0], [5], [123_456_789], [-3_000_000]];

fn entries() -> Vec<String> {
    ENTRIES.iter().map(|s| (*s).to_string()).collect()
}

/// How much smaller `after` is than `before`, in tenths of a percent.
fn shrink_permille(before: usize, after: usize) -> usize {
    before.saturating_sub(after) * 1000 / before.max(1)
}

fn wasm(module: &Module, opts: WasmBuildOptions) -> WasmArtifact {
    compile_module_wasm_for_entries_with_options(module, Some(ENTRIES), opts).unwrap_or_else(|e| panic!("WASM: {e}"))
}

/// `Some(value)` or `None` for a trap, on the unspecialized Cranelift JIT.
fn jit(module: &Module, f: &str, x: i64) -> Option<i64> {
    let compiled = compile_module_native(module).unwrap_or_else(|e| panic!("JIT: {e}"));
    let _guard = lock_and_reset();
    match compiled.call_i64(f, &[x]) {
        Ok(v) => Some(v),
        Err(JitError::RuntimeTrap { .. }) => None,
        Err(e) => panic!("JIT {f}({x}): {e}"),
    }
}

fn run_wasm(art: &WasmArtifact, f: &str, x: i64) -> Option<i64> {
    let _guard = lock_and_reset();
    match run_wasm_with_runtime(&art.bytes, f, &[x]) {
        Ok(v) => Some(v),
        Err(WasmError::Trap { .. }) => None,
        Err(e) => panic!("WASM {f}({x}): {e}"),
    }
}

/// The `define` line of `f` (its exported signature).
fn define_line<'a>(ir: &'a str, f: &str) -> &'a str {
    fn_ir_exact(ir, f).lines().next().unwrap_or_default()
}

#[test]
fn constant_policy_calls_shrink_llvm_ir_and_keep_exported_abis() {
    let module = check_sal(SRC);
    let roots: Vec<&str> = ENTRIES.to_vec();
    let plain = emit_module_llvm_ir(&module, Some(&roots)).unwrap_or_else(|e| panic!("LLVM IR: {e}"));
    for facts in [None, Some(ProvedFacts::default())] {
        let options = LlvmBuildOptions { entries: Some(entries()), proved_facts: facts.clone(), ..LlvmBuildOptions::default() };
        let (spec, _) = emit_module_llvm_ir_with(&module, &options).unwrap_or_else(|e| panic!("LLVM IR: {e}"));
        let pm = shrink_permille(plain.len(), spec.len());
        eprintln!("wave4d LLVM IR (proofs: {}): {} -> {} bytes ({}.{}% smaller)", facts.is_some(), plain.len(), spec.len(), pm / 10, pm % 10);
        assert!(spec.len() < plain.len(), "specialized IR must shrink:\n{spec}");
        assert!(!spec.contains("@\"policy\"(") && spec.contains("@\"policy$spec0\"(") && spec.contains("@\"policy$spec1\"("), "{spec}");
        assert!(define_line(&spec, "policy$spec0").starts_with("define internal"), "clones are internal");
        for f in ENTRIES {
            assert_eq!(define_line(&plain, f), define_line(&spec, f), "exported ABI of `{f}` unchanged");
        }
        let divides = ["divide$spec0", "divide$spec1"].map(|c| fn_ir_exact(&spec, c).contains("@.sal.trap"));
        assert_eq!(divides.iter().filter(|t| **t).count(), 1, "only the checked `x / 0` clone keeps its trap:\n{spec}");
    }
}

#[test]
fn release_size_and_proofs_wasm_shrink_with_bit_identical_results() {
    let module = check_sal(SRC);
    let plain = wasm(&module, WasmBuildOptions::default());
    let builds = [
        ("--release", WasmBuildOptions { release: true, ..WasmBuildOptions::default() }),
        ("--size", WasmBuildOptions { opt_size: true, ..WasmBuildOptions::default() }),
        ("--proofs", WasmBuildOptions { proved_facts: Some(ProvedFacts::default()), ..WasmBuildOptions::default() }),
    ];
    let thinned: Vec<(&str, WasmArtifact)> = builds.into_iter().map(|(label, opts)| (label, wasm(&module, opts))).collect();
    for (label, art) in &thinned {
        let pm = shrink_permille(plain.bytes.len(), art.bytes.len());
        eprintln!("wave4d WASM {label}: {} -> {} bytes ({}.{}% smaller)", plain.bytes.len(), art.bytes.len(), pm / 10, pm % 10);
        assert!(art.bytes.len() < plain.bytes.len(), "{label} .wasm must shrink");
        assert_eq!(art.exports, plain.exports, "{label}: exported entries unchanged");
    }
    if !node_available() {
        eprintln!("skipping WASM execution: node not found");
        return;
    }
    for f in VALUE_FNS.iter().chain(&["trapRun"]) {
        for [x] in ARGS {
            let want = jit(&module, f, *x);
            assert_eq!(run_wasm(&plain, f, *x), want, "plain WASM {f}({x})");
            for (label, art) in &thinned {
                assert_eq!(run_wasm(art, f, *x), want, "{label} WASM {f}({x})");
            }
        }
    }
}

#[test]
fn llvm_release_and_size_objects_match_the_jit_and_still_trap() {
    let module = check_sal(SRC);
    let mut cases: Vec<ParityCase> = Vec::new();
    for f in VALUE_FNS {
        for x in ARGS {
            let v = jit(&module, f, x[0]).unwrap_or_else(|| panic!("{f}({}) must not trap", x[0]));
            cases.push((f, x.as_slice(), ParityExp::V(v)));
        }
    }
    assert_eq!(jit(&module, "trapRun", 5), None, "the JIT traps on `x / 0`");
    cases.push(("trapRun", ARGS[2].as_slice(), ParityExp::Trap));
    run_llvm_o3_oz_cases("wave4d_spec", &module, Some(entries()), &cases, false);
}

/// `Certified` facts for every site of the functions in `fns` (never `divide`, whose `x / 0`
/// really traps).
fn certified(module: &Module, fns: &[&str]) -> ProvedFacts {
    let fir = lower_module_to_fir(module, None).unwrap_or_else(|e| panic!("FIR: {e}"));
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| fns.contains(&f.name.as_str())) {
        let elide_sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    out
}

#[test]
fn certified_proofs_builds_keep_redirected_argument_checks_elided() {
    let module = check_sal(SRC);
    let ir = |facts: Option<ProvedFacts>| {
        let options = LlvmBuildOptions { entries: Some(entries()), proved_facts: facts, ..LlvmBuildOptions::default() };
        emit_module_llvm_ir_with(&module, &options).unwrap_or_else(|e| panic!("LLVM IR: {e}")).0
    };
    let (checked, proved) = (ir(None), ir(Some(certified(&module, &["runFast", "runSafe"]))));
    // `x + 1` is a top-level argument of a redirected call: its certified key follows it.
    assert!(fn_ir_body(&checked, "runFast").contains("with.overflow"), "{checked}");
    assert!(!fn_ir_body(&proved, "runFast").contains("with.overflow"), "{proved}");
    assert!(proved.contains("@\"policy$spec0\"(") && !proved.contains("@\"policy\"("), "{proved}");
    // A certified callee keeps its proof-driven elision instead of being specialized.
    let all = ir(Some(certified(&module, &["policy", "runFast", "runSafe"])));
    assert!(all.contains("@\"policy\"(") && !all.contains("policy$spec"), "{all}");
    assert!(!fn_ir_body(&all, "policy").contains("with.overflow"), "certified `policy` checks stay elided:\n{all}");
    let art = wasm(&module, WasmBuildOptions { proved_facts: Some(certified(&module, &["runFast", "runSafe"])), ..WasmBuildOptions::default() });
    if !node_available() {
        eprintln!("skipping WASM execution: node not found");
        return;
    }
    for f in VALUE_FNS.iter().chain(&["trapRun"]) {
        for [x] in ARGS {
            assert_eq!(run_wasm(&art, f, *x), jit(&module, f, *x), "certified --proofs WASM {f}({x})");
        }
    }
}

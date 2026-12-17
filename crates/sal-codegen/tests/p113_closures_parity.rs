//! Phase 1.1.3 end to end on real SAL source: closures parsed by `parse_module`, round-tripped
//! through the pretty-printer, checked, classified by `TargetCompat`, evaluated by the
//! `sal-burnin` reference interpreter, monomorphized (Mode A specialization and Mode B
//! defunctionalization) into verified `SAL-MIR`, then compiled and executed on the Cranelift JIT,
//! Cranelift AOT, LLVM `-O3` / `-Oz`, WebAssembly, C11, Rust, Swift, Kotlin, JS, WGSL (`naga` +
//! `sal-wgsl-runner`) and PLC ST (`iec2c`), every result pinned to a hand-written oracle.
//!
//! Every former `SEAM-n` cross-agent seam is closed and its assertion runs live: no test here
//! is `#[ignore]`d. Kotlin and JS reject scalar `edit` parameters by design (`UsesScalarEdit`),
//! so they run the record-`edit` variant `CORE32_RECORD` of Program 1 instead.

mod common;
mod p113_closures_parity_helpers;

use common::lock_and_reset;
use p113_closures_parity_helpers::{Expected, Width, aot, assert_emitted, assert_printed_checks, assert_rows, checked, front_end, interpret, llvm, wasm};
use sal_burnin::diff_emit::{execute_wgsl_with_tool, validate_and_run_st_with_tool, validate_wgsl_with_tool};
use sal_burnin::diff_exec::{SUBPROCESS_TIMEOUT, naga_bin, st_validator_tool, wgsl_runner_bin};
use sal_codegen::runtime::sal_rt_live_allocations;
use sal_codegen::{EmitError, EmitTarget, compile_module_native, emit_module};
use sal_core::{TargetId, TargetIncompatibilityReason as Why, analyze_module_targets, check_module, parse_module};

/// Program 1: pure Core32 non-escaping closures (`read` capture of `scale`, `edit` capture of
/// the caller's `acc`, an empty capture, and `f` forwarded from `twice` into `apply`).
const CORE32: &str = "\
function apply(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return f(x)\nend\n\
function twice(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return apply(apply(x, f), f)\nend\n\
function run(k: Int32) returns Int32\n  let scale: Int32 = k + 3\n  var acc: Int32 = 0\n  let scaled = apply(k, function(v: Int32) returns Int32 do\n    return v * scale\n  end)\n  let counted = apply(k, function(v: Int32) returns Int32 do\n    acc = acc + v + 1\n    return acc\n  end)\n  let bumped = apply(k, function(v: Int32) returns Int32 do\n    return v + 7\n  end)\n  let fwd = twice(k, function(v: Int32) returns Int32 do\n    acc = acc + 1\n    return v * 2 + scale\n  end)\n  return scaled * 1000000 + counted * 10000 + bumped * 100 + fwd + acc\nend\n";

/// `run(k)` inputs; `40000` overflows `k * scale` and must trap everywhere.
const CORE32_KS: [i64; 7] = [0, 1, 2, 5, -4, 9, 40_000];

/// Independent oracle for `CORE32::run` with checked `Int32` arithmetic.
fn core32_oracle(k: i64) -> Option<i64> {
    let k = i32::try_from(k).ok()?;
    let scale = k.checked_add(3)?;
    let scaled = k.checked_mul(scale)?;
    let counted = k.checked_add(1)?;
    let bumped = k.checked_add(7)?;
    let fwd = k.checked_mul(2)?.checked_add(scale)?.checked_mul(2)?.checked_add(scale)?;
    let acc = counted.checked_add(2)?;
    let high = scaled.checked_mul(1_000_000)?.checked_add(counted.checked_mul(10_000)?)?;
    Some(i64::from(high.checked_add(bumped.checked_mul(100)?)?.checked_add(fwd)?.checked_add(acc)?))
}

fn core32_expected() -> Vec<(i64, Option<i64>)> {
    let rows: Vec<(i64, Option<i64>)> = CORE32_KS.iter().map(|&k| (k, core32_oracle(k))).collect();
    assert_eq!(rows[0], (0, Some(10_712)), "oracle sanity");
    assert_eq!(rows[6], (40_000, None), "oracle sanity");
    rows
}

/// Program 1 for Kotlin and JS, which reject scalar `edit` parameters: the same closures and
/// results as `CORE32` (`read` capture of `scale`, an empty capture, `f` forwarded from `twice`
/// into `apply`), but the mutable counter is a `Tally` record captured by `edit`.
const CORE32_RECORD: &str = "\
record Tally\n  n: Int32\nend\n\
function apply(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return f(x)\nend\n\
function twice(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return apply(apply(x, f), f)\nend\n\
function run(k: Int32) returns Int32\n  let scale: Int32 = k + 3\n  var tally = Tally(n: 0)\n  let scaled = apply(k, function(v: Int32) returns Int32 do\n    return v * scale\n  end)\n  let counted = apply(k, function(v: Int32) returns Int32 do\n    tally.n = tally.n + v + 1\n    return tally.n\n  end)\n  let bumped = apply(k, function(v: Int32) returns Int32 do\n    return v + 7\n  end)\n  let fwd = twice(k, function(v: Int32) returns Int32 do\n    tally.n = tally.n + 1\n    return v * 2 + scale\n  end)\n  return scaled * 1000000 + counted * 10000 + bumped * 100 + fwd + tally.n\nend\n";

/// Program 2: escaping first-class closures (returned, called through `Expr::CallExpr`, bound
/// locally, selected across `if` / `else`, stored in a record, and passed to a generic `applyGen`).
const ESCAPING: &str = "\
record Handler\n  cb: Fn(Int) returns Int\n  bias: Int\nend\n\
function makeAdder(k: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x + k\n  end\nend\n\
function makeScaler(m: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x * m\n  end\nend\n\
function choose(flag: Bool, k: Int) returns Fn(Int) returns Int\n  let f = if flag\n    makeAdder(k)\n  else\n    makeScaler(k)\n  end\n  return f\nend\n\
function fire(h: Handler, x: Int) returns Int\n  return (h.cb)(x) + h.bias\nend\n\
function applyGen<a, b>(x: a, f: Fn(a) returns b) returns b\n  return f(x)\nend\n\
function entry(k: Int) returns Int\n  if k == 0\n    return makeAdder(10)(32)\n  end\n  if k == 1\n    let add = makeAdder(10)\n    return add(32)\n  end\n  if k == 2 or k == 3\n    let f = choose(k == 2, 7)\n    return f(6)\n  end\n  if k == 4\n    let h = Handler(cb: makeAdder(5), bias: 100)\n    return (h.cb)(37) + h.bias\n  end\n  if k == 5\n    return fire(Handler(cb: makeScaler(3), bias: 1), 14)\n  end\n  if k == 6\n    return applyGen(20, makeAdder(22))\n  end\n  if k == 7\n    let big = applyGen<Int, Bool>(5, function(x: Int) returns Bool do\n      return x > 3\n    end)\n    if big\n      return applyGen<Int, Int>(k, makeScaler(6))\n    end\n    return 0\n  end\n  if k == 8\n    let g = if k > 7\n      function(x: Int) returns Int do\n        return x - k\n      end\n    else\n      makeAdder(0)\n    end\n    return g(50)\n  end\n  return makeAdder(9223372036854775807)(k)\nend\n";

/// `entry(k)` of `ESCAPING`; `k == 9` overflows inside the escaped adder and must trap.
const ESCAPING_EXPECTED: &Expected = &[(0, Some(42)), (1, Some(42)), (2, Some(13)), (3, Some(42)), (4, Some(142)), (5, Some(43)), (6, Some(42)), (7, Some(42)), (8, Some(42)), (9, None)];

/// Program 3: closures capturing `Own<Node>` lists by `read` (a deep clone per environment) and
/// by `take` (`FnOnce`, called once locally and once through a `take` parameter).
const OWNED: &str = "\
record Node\n  value: Int\n  next: Option<Own<Node>>\nend\n\
function build(n: Int) returns Option<Own<Node>> effects [alloc]\n  var head: Option<Own<Node>> = None\n  for i in 0..n\n    head = Some(own(Node(value: i, next: take head)))\n  end\n  return head\nend\n\
function total(xs: Option<Own<Node>>) returns Int\n  return match xs\n    case Some(n)\n      unbox(n).value + total(unbox(n).next)\n    case None\n      0\n  end\nend\n\
function drain(take xs: Option<Own<Node>>) returns Int\n  return total(xs) * 2\nend\n\
function call0(f: Fn() returns Int) returns Int\n  return f() + f()\nend\n\
function once(take f: FnOnce() returns Int) returns Int\n  return f()\nend\n\
function readCapture(n: Int) returns Int effects [alloc]\n  let list = build(n)\n  let sum = function() returns Int do\n    return total(list)\n  end\n  return sum() * 1000 + call0(sum) * 10 + total(list)\nend\n\
function takeCapture(n: Int) returns Int effects [alloc]\n  let list = build(n)\n  let consume: FnOnce() returns Int = function() returns Int do\n    return drain(take list)\n  end\n  return consume()\nend\n\
function takeVia(n: Int) returns Int effects [alloc]\n  let list = build(n)\n  return once(take function() returns Int do\n    return drain(take list)\n  end)\nend\n";

/// `(function, n, expected)` for `OWNED`, with `t = n (n - 1) / 2` the list total. The reference
/// interpreter bounds recursion at 64 calls, so it checks the rows with `n <= INTERP_MAX_N`.
fn owned_cases() -> Vec<(&'static str, i64, i64)> {
    let mut cases = Vec::new();
    for n in [0_i64, 3, INTERP_MAX_N, 200] {
        let t = n * (n - 1) / 2;
        cases.extend([("readCapture", n, 1021 * t), ("takeCapture", n, 2 * t), ("takeVia", n, 2 * t)]);
    }
    cases
}

const INTERP_MAX_N: i64 = 40;
const HOSTED: [EmitTarget; 5] = [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Js];

fn ks(want: &Expected) -> Vec<i64> {
    want.iter().map(|(k, _)| *k).collect()
}

#[test]
fn core32_front_end_target_compat_and_interpreter() {
    let module = front_end(CORE32);
    assert_printed_checks(CORE32);
    let report = analyze_module_targets(&module);
    for name in ["apply", "twice"] {
        assert_eq!(report.functions[name].facts.compatible_targets, TargetId::ALL.to_vec(), "{}", report.functions[name]);
    }
    let run = &report.functions["run"];
    let no_scalar_edit: Vec<TargetId> = TargetId::ALL.into_iter().filter(|t| !matches!(t, TargetId::Kotlin | TargetId::Js)).collect();
    assert_eq!(run.facts.compatible_targets, no_scalar_edit, "{run}");
    for target in [TargetId::Kotlin, TargetId::Js] {
        assert_eq!(run.reasons(target), vec![Why::UsesScalarEdit], "{run}");
    }
    let want = core32_expected();
    assert_rows("interpreter", &interpret(&module, "run", Width::I32, &ks(&want)), &want);
}

#[test]
fn core32_matches_on_jit_aot_llvm_and_wasm() {
    let module = front_end(CORE32);
    let want = core32_expected();
    {
        let _guard = lock_and_reset();
        let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
        let got: Vec<Option<String>> = CORE32_KS.iter().map(|&k| jit.call_i32("run", &[i32::try_from(k).unwrap_or(0)]).ok().map(|v| v.to_string())).collect();
        assert_rows("JIT", &got, &want);
    }
    assert_rows("AOT", &aot(&module, "run", Width::I32, &CORE32_KS, false), &want);
    for (opt, got) in llvm(&module, "run", Width::I32, &CORE32_KS, false).unwrap_or_default() {
        assert_rows(&format!("LLVM {opt:?}"), &got, &want);
    }
    wasm(&module, "run", Width::I32, &want);
}

#[test]
fn core32_matches_on_c11_rust_and_swift() {
    let module = front_end(CORE32);
    for target in [EmitTarget::C, EmitTarget::Rust, EmitTarget::Swift] {
        assert_emitted(target, &module, "run", Width::I32, &core32_expected());
    }
}

#[test]
fn core32_matches_on_kotlin_and_js() {
    let scalar_edit = checked(CORE32);
    for target in [EmitTarget::Kotlin, EmitTarget::Js] {
        match emit_module(&scalar_edit, target) {
            Err(EmitError::Unsupported { construct, .. }) => assert!(construct.contains("scalar `edit` parameter `acc`"), "{target:?}: {construct}"),
            Ok(code) => panic!("{target:?} accepted a scalar `edit` capture:\n{code}"),
        }
    }
    let module = front_end(CORE32_RECORD);
    assert_printed_checks(CORE32_RECORD);
    let report = analyze_module_targets(&module);
    for name in ["apply", "twice", "run"] {
        assert_eq!(report.functions[name].facts.compatible_targets, TargetId::ALL.to_vec(), "{}", report.functions[name]);
    }
    let want = core32_expected();
    assert_rows("interpreter", &interpret(&module, "run", Width::I32, &ks(&want)), &want);
    for target in [EmitTarget::Kotlin, EmitTarget::Js] {
        assert_emitted(target, &module, "run", Width::I32, &want);
    }
}

/// `CORE32` plus a nullary `entry` calling `run(k)`, as the device runners require.
fn core32_device_module(k: i64) -> sal_core::ast::Module {
    checked(&format!("{CORE32}function entry() returns Int32\n  return run({k})\nend\n"))
}

#[test]
fn core32_emits_on_wgsl() {
    for (k, _) in core32_expected() {
        let code = emit_module(&core32_device_module(k), EmitTarget::Wgsl).unwrap_or_else(|e| panic!("emit WGSL k={k}: {e}"));
        assert!(code.contains("fn run(k: i32) -> i32") && code.contains("ptr<function, i32>"), "k={k}:\n{code}");
    }
}

#[test]
fn core32_validates_and_runs_live_on_wgsl() {
    let (naga, runner) = (naga_bin(), wgsl_runner_bin());
    for (k, want) in core32_expected() {
        let code = emit_module(&core32_device_module(k), EmitTarget::Wgsl).unwrap_or_else(|e| panic!("emit WGSL k={k}: {e}"));
        let tag = format!("p113_wgsl_{k}");
        match naga {
            Some(naga) => validate_wgsl_with_tool(&code, naga, SUBPROCESS_TIMEOUT, &tag, None).unwrap_or_else(|e| panic!("naga k={k}: {e:?}\n{code}")),
            None => eprintln!("SKIP p113 WGSL naga validation k={k}: naga not found"),
        }
        let Some(runner) = runner else {
            eprintln!("SKIP p113 WGSL execution k={k}: sal-wgsl-runner not found");
            continue;
        };
        let got = execute_wgsl_with_tool(&code, Some("entry"), want, runner, SUBPROCESS_TIMEOUT, &tag, None);
        match want {
            Some(v) => assert_eq!(got.map(|(value, _)| i64::from(value)), Ok(v), "WGSL k={k}"),
            None => assert!(got.is_err(), "WGSL k={k} must fault, got {got:?}"),
        }
    }
}

#[test]
fn core32_emits_and_runs_on_plc_st() {
    for (k, want) in core32_expected() {
        let code = emit_module(&core32_device_module(k), EmitTarget::St).unwrap_or_else(|e| panic!("emit ST k={k}: {e}"));
        let Some((kind, bin)) = st_validator_tool() else {
            eprintln!("SKIP p113 PLC ST execution k={k}: iec2c / plc not found");
            continue;
        };
        let got = validate_and_run_st_with_tool(&code, want.unwrap_or(0), kind, bin, SUBPROCESS_TIMEOUT, &format!("p113_st_{k}"), None);
        assert_eq!(got.is_ok(), want.is_some(), "PLC ST k={k}: {got:?}\n{code}");
    }
}

#[test]
fn escaping_front_end_target_compat_and_interpreter() {
    let module = front_end(ESCAPING);
    assert_hosted_only(&module, &["makeAdder", "makeScaler", "choose", "fire"]);
    assert_rows("interpreter", &interpret(&module, "entry", Width::I64, &ks(ESCAPING_EXPECTED)), ESCAPING_EXPECTED);
}

/// `names` lower on the CPU and hosted targets only; WGSL and PLC ST reject the payload choice.
fn assert_hosted_only(module: &sal_core::ast::Module, names: &[&str]) {
    let report = analyze_module_targets(module);
    let hosted = [TargetId::Native, TargetId::Wasm, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js];
    for name in names {
        let symbol = &report.functions[*name];
        assert_eq!(symbol.facts.compatible_targets, hosted.to_vec(), "{symbol}");
        for device in [TargetId::Wgsl, TargetId::St] {
            assert!(symbol.reasons(device).contains(&Why::UsesPayloadChoice), "{symbol}");
        }
    }
}

#[test]
fn escaping_entry_target_compat_sees_through_local_closures() {
    assert_hosted_only(&front_end(ESCAPING), &["entry"]);
}

#[test]
fn escaping_matches_on_jit_aot_llvm_and_wasm() {
    let module = front_end(ESCAPING);
    {
        let _guard = lock_and_reset();
        let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
        let got: Vec<Option<String>> = ESCAPING_EXPECTED.iter().map(|&(k, _)| jit.call_i64("entry", &[k]).ok().map(|v| v.to_string())).collect();
        assert_rows("JIT", &got, ESCAPING_EXPECTED);
    }
    assert_rows("AOT", &aot(&module, "entry", Width::I64, &ks(ESCAPING_EXPECTED), false), ESCAPING_EXPECTED);
    for (opt, got) in llvm(&module, "entry", Width::I64, &ks(ESCAPING_EXPECTED), false).unwrap_or_default() {
        assert_rows(&format!("LLVM {opt:?}"), &got, ESCAPING_EXPECTED);
    }
    wasm(&module, "entry", Width::I64, ESCAPING_EXPECTED);
}

#[test]
fn escaping_matches_on_c11_rust_swift_kotlin_and_js() {
    let module = front_end(ESCAPING);
    for target in HOSTED {
        assert_emitted(target, &module, "entry", Width::I64, ESCAPING_EXPECTED);
    }
}

#[test]
fn escaping_closures_are_rejected_on_wgsl_and_plc_st() {
    let module = checked(ESCAPING);
    for target in [EmitTarget::Wgsl, EmitTarget::St] {
        match emit_module(&module, target) {
            Err(EmitError::Unsupported { construct, .. }) => {
                assert!(construct.contains("choice") && construct.contains("__sal_fn_"), "{target:?} must reject the closure payload choice: {construct}");
                assert!(!construct.contains("heap runtime"), "{target:?} reported the bogus heap-runtime rejection: {construct}");
            }
            Ok(code) => panic!("{target:?} accepted escaping closures:\n{code}"),
        }
    }
}

#[test]
fn escaping_closure_rejection_names_the_closure_not_the_heap_runtime() {
    let module = checked(ESCAPING);
    for target in [EmitTarget::Wgsl, EmitTarget::St] {
        let Err(EmitError::Unsupported { construct, .. }) = emit_module(&module, target) else { panic!("{target:?} accepted escaping closures") };
        assert!(!construct.contains("heap runtime"), "{target:?}: {construct}");
    }
}

#[test]
fn escaping_pretty_output_still_checks() {
    assert_printed_checks(ESCAPING);
}

/// Interpreter and JIT agree with `want` on `entry(0)` of a program that must check.
fn small_program(src: &str, want: i64) {
    let module = front_end(src);
    assert_rows("interpreter", &interpret(&module, "entry", Width::I64, &[0]), &[(0, Some(want))]);
    let _guard = lock_and_reset();
    let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    assert_eq!(jit.call_i64("entry", &[0]).ok(), Some(want), "JIT");
}

#[test]
fn generic_higher_order_inference_through_fn_arguments() {
    let src = "\
function makeAdder(k: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x + k\n  end\nend\n\
function applyGen<a, b>(x: a, f: Fn(a) returns b) returns b\n  return f(x)\nend\n\
function entry(k: Int) returns Int\n  let big = applyGen(5, function(x: Int) returns Bool do\n    return x > 3\n  end)\n  let same = applyGen(20, makeAdder(22))\n  if big\n    return same + k\n  end\n  return 0\nend\n";
    small_program(src, 42);
}

#[test]
fn record_field_closure_called_with_method_syntax() {
    let src = "\
record Handler\n  cb: Fn(Int) returns Int\n  bias: Int\nend\n\
function makeAdder(k: Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return x + k\n  end\nend\n\
function entry(k: Int) returns Int\n  let h = Handler(cb: makeAdder(5), bias: 100)\n  return h.cb(37) + h.bias + k\nend\n";
    small_program(src, 142);
}

#[test]
fn owned_captures_are_deep_cloned_or_moved_and_leak_free() {
    let module = front_end(OWNED);
    assert_printed_checks(OWNED);
    let report = analyze_module_targets(&module);
    for name in ["readCapture", "takeCapture", "takeVia"] {
        let want = vec![TargetId::Native, TargetId::Wasm];
        assert_eq!(report.functions[name].facts.compatible_targets, want, "{}", report.functions[name]);
    }
    let _guard = lock_and_reset();
    let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    for (name, n, want) in owned_cases() {
        if n <= INTERP_MAX_N {
            assert_rows(&format!("interpreter {name}"), &interpret(&module, name, Width::I64, &[n]), &[(n, Some(want))]);
        }
        assert_eq!(jit.call_i64(name, &[n]).ok(), Some(want), "JIT {name}({n})");
        assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}({n}) leaked");
    }
}

#[test]
fn owned_captures_match_and_release_everything_on_aot_and_llvm() {
    let module = front_end(OWNED);
    for name in ["readCapture", "takeCapture", "takeVia"] {
        let cases: Vec<(i64, i64)> = owned_cases().into_iter().filter(|(f, ..)| *f == name).map(|(_, n, v)| (n, v)).collect();
        let ns: Vec<i64> = cases.iter().map(|(n, _)| *n).collect();
        let want: Vec<Option<String>> = cases.iter().map(|(_, v)| Some(format!("{v} 0"))).collect();
        assert_eq!(aot(&module, name, Width::I64, &ns, true), want, "AOT {name}");
        for (opt, got) in llvm(&module, name, Width::I64, &ns, true).unwrap_or_default() {
            assert_eq!(got, want, "LLVM {opt:?} {name}");
        }
    }
}

/// `(label, source, needles)`: the source parses, and checking it reports every needle.
const REJECTED: &[(&str, &str, &[&str])] = &[
    ("escaping edit capture", "function bump(edit x: Int) returns Fn() returns Int\n  return function() returns Int do\n    x = x + 1\n    return x\n  end\nend\n", &["escaping closure", "by `edit` borrow"]),
    ("FnOnce called twice", "function callTwice(take cb: FnOnce() returns Int) returns Int\n  let a = cb()\n  return a + cb()\nend\n", &["use of moved value `cb`"]),
    ("FnOnce parameter dropped", "function dropIt(take cb: FnOnce() returns Int) returns Int\n  return 0\nend\n", &["linear `must` value `cb"]),
    ("FnOnce local dropped", "function dropLocal() returns Int\n  let once: FnOnce() returns Int = function() returns Int do\n    return 1\n  end\n  return 0\nend\n", &["linear `must` value `once"]),
    ("edit capture of a read parameter", "function g(n: Int) returns Int\n  let f = function() returns Unit do\n    n = n + 1\n  end\n  f()\n  return n\nend\n", &["cannot capture immutable binding `n` by `edit`"]),
    ("edit capture of a let binding", "function g() returns Int\n  let n = 1\n  let f = function() returns Unit do\n    n = n + 1\n  end\n  f()\n  return n\nend\n", &["cannot capture immutable binding `n` by `edit`"]),
    ("edit capture aliased by `edit x`", "function poke(edit v: Int, f: Fn() returns Unit) returns Unit\n  f()\n  v = v + 1\nend\nfunction g() returns Int\n  var x = 0\n  poke(edit x, function() returns Unit do\n    x = x + 1\n  end)\n  return x\nend\n", &["MVS aliasing violation"]),
    ("edit capture aliased by `read x`", "function peek(v: Int, f: Fn() returns Unit) returns Int\n  f()\n  return v\nend\nfunction g() returns Int\n  var x = 0\n  return peek(x, function() returns Unit do\n    x = x + 1\n  end)\nend\n", &["MVS aliasing violation"]),
    ("effectful closure into a pure caller", "extern function ping() returns Int effects [io, ffi]\nfunction ho(cb: Fn(Int) returns Int) returns Int\n  return cb(1)\nend\nfunction outer() returns Int effects [ffi]\n  return ho(function(x: Int) returns Int effects [io] do\n    return x + ping()\n  end)\nend\n", &["higher-order effect violation", "may suspend"]),
    ("Secret sink inside a closure", "extern function emit(v: Secret<Int>) returns Unit effects [log, ffi]\nfunction leak(s: Secret<Int>) returns Int effects [log, ffi]\n  let f = function() returns Unit effects [log] do\n    emit(s)\n  end\n  f()\n  return 0\nend\n", &["closure passes secret `s` into sink `emit`"]),
];

#[test]
fn checker_rejects_closure_misuse_from_real_source() {
    let mut missing = Vec::new();
    for (label, src, needles) in REJECTED {
        let module = parse_module(src).unwrap_or_else(|e| panic!("{label}: parse failed: {e}\n{src}"));
        let messages: Vec<String> = match check_module(&module) {
            Ok(()) => Vec::new(),
            Err(e) => e.diagnostics.iter().map(|d| d.message.clone()).collect(),
        };
        if needles.iter().any(|n| !messages.iter().any(|m| m.contains(n))) {
            missing.push(format!("{label}: expected {needles:?}, got {messages:?}"));
        }
    }
    assert!(missing.is_empty(), "checker accepted or misreported:\n{}", missing.join("\n"));
}

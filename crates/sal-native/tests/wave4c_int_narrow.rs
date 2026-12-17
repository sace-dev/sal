//! Wave 4C proved integer narrowing (`sal_mir::opt::int_narrow`) through the real backends.
//!
//! * LLVM IR of a release build computes bounded `for` counters and derived locals in `i32`
//!   (`add nsw i32`, no overflow intrinsic), stores private record fields as `i8` / `i16` / `i32`
//!   (a smaller record `alloca`), and keeps every exported signature `i64`; an unbounded loop
//!   and a possibly overflowing product stay `i64` with their overflow checks.
//! * A release / `--proofs` `.wasm` is smaller than the dev build of the same module.
//! * Every case returns the bit-identical value, or traps, on the Cranelift JIT, LLVM `-O3` /
//!   `-Oz`, LLVM `-O3 --proofs`, and WASM dev / release / `--proofs`, across edge values
//!   (`0`, `-128`, `127`, `32767`, `i32::MAX`, `i32::MIN`, out-of-`requires` inputs, overflow).
//! * The Neon audit counterexamples (`%` of a divisor range spanning the dividend, `for` heads
//!   at exit / on an empty range, a `requires` that runs before a later one) keep their checks.

mod common;

use common::native::{NativeOutcome, c_harness, fn_ir_body, link_object, run_native_case};
use common::{TempDir, check_sal, lock_and_reset, node_available};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_module_to_fir;
use sal_mir::mir::TRAP_DIV_ZERO;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, WasmBuildOptions, WasmError, compile_module_llvm_object, compile_module_native, compile_module_wasm_with_options};

const SRC: &str = "record Mix\n  lo: Int\n  mid: Int\n  hi: Int\nend\n\n\
function edges(x: Int) returns Int\n  requires x >= -2147483648 and x <= 2147483647\n  let a = x\n  \
var m = Mix(lo: 0, mid: 0, hi: 0)\n  m.lo = x % 100\n  m.mid = x % 30000\n  m.hi = a\n  return m.lo + m.mid * 7 + m.hi\nend\n\n\
function tri(n: Int) returns Int\n  requires n >= 0 and n <= 65535\n  var s = 0\n  var m = Mix(lo: 0, mid: 0, hi: 0)\n  \
for i in 0..n\n    let t = i * 3 % 256\n    m.lo = t - 128\n    s = s + t + m.lo\n  end\n  return s + m.lo\nend\n\n\
function square2(x: Int) returns Int\n  requires x >= -2147483648 and x <= 2147483647\n  let y = x * x\n  return y * 2\nend\n\n\
function wideLoop(n: Int) returns Int\n  var s = 0\n  for i in 0..n\n    s = s + i\n  end\n  return s\nend\n";

const I32_MAX: i64 = i32::MAX as i64;
const I32_MIN: i64 = i32::MIN as i64;

/// Every `(function, argument)` pinned across backends.
const CASES: &[(&str, i64)] = &[
    ("edges", 0), ("edges", -128), ("edges", 127), ("edges", 99), ("edges", -99), ("edges", 32767), ("edges", -32768),
    ("edges", I32_MAX), ("edges", I32_MIN), ("edges", I32_MAX + 1), ("edges", I32_MIN - 1),
    ("tri", 0), ("tri", 1), ("tri", 255), ("tri", 256), ("tri", 65535), ("tri", 65536), ("tri", -1),
    ("square2", 0), ("square2", 46341), ("square2", I32_MAX), ("square2", I32_MIN), ("square2", I32_MAX + 1),
    ("wideLoop", 0), ("wideLoop", 10), ("wideLoop", 100_000), ("wideLoop", -5),
];

/// Honest facts: every site of `edges` and `tri` is safe under their `requires`, so certify
/// those; `square2`'s `y * 2` can overflow and `wideLoop` is unbounded, so they get none.
fn honest_facts(module: &Module) -> ProvedFacts {
    let fir = lower_module_to_fir(module, None).unwrap_or_else(|e| panic!("fir: {e}"));
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| f.name == "edges" || f.name == "tri") {
        let elide_sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    out
}

fn llvm_ir(module: &Module, facts: Option<ProvedFacts>) -> String {
    let options = LlvmBuildOptions { proved_facts: facts, ..LlvmBuildOptions::default() };
    emit_module_llvm_ir_with(module, &options).unwrap_or_else(|e| panic!("LLVM IR: {e}")).0
}

#[test]
fn llvm_ir_narrows_counters_and_private_fields_and_keeps_wide_abis() {
    let module = check_sal(SRC);
    for facts in [None, Some(honest_facts(&module))] {
        let ir = llvm_ir(&module, facts.clone());
        let label = if facts.is_some() { "--proofs" } else { "release" };
        for f in ["edges", "tri", "square2", "wideLoop"] {
            assert!(ir.contains(&format!("define i64 @\"{f}\"(i64 %p0)")), "{label}: exported `{f}` keeps its i64 ABI:\n{ir}");
        }
        let tri = fn_ir_body(&ir, "tri");
        assert!(tri.contains("alloca i32"), "{label}: the `for` counter narrows to i32:\n{tri}");
        assert!(tri.contains("mul nsw i32") && !tri.contains("smul.with.overflow"), "{label}: `i * 3` runs as a proved i32 multiply:\n{tri}");
        assert!(tri.contains("to i8"), "{label}: `m.lo` is stored as i8:\n{tri}");
        let edges = fn_ir_body(&ir, "edges");
        assert!(edges.contains("alloca [8 x i8]") && !edges.contains("[24 x i8]"), "{label}: Mix shrinks from 24 to 8 bytes:\n{edges}");
        assert!(edges.contains("to i16") && edges.contains("to i8"), "{label}: i16 / i8 field stores:\n{edges}");
        let square = fn_ir_body(&ir, "square2");
        assert!(square.contains("smul.with.overflow.i64"), "{label}: `y * 2` may overflow and keeps its i64 check:\n{square}");
        let wide = fn_ir_body(&ir, "wideLoop");
        assert!(!wide.contains("alloca i32"), "{label}: an unbounded counter stays i64:\n{wide}");
    }
}

fn wasm(module: &Module, opts: WasmBuildOptions) -> Vec<u8> {
    compile_module_wasm_with_options(module, opts).unwrap_or_else(|e| panic!("WASM: {e}")).bytes
}

fn wasm_builds(module: &Module) -> [(&'static str, Vec<u8>); 4] {
    let facts = Some(honest_facts(module));
    [
        ("wasm dev", wasm(module, WasmBuildOptions::default())),
        ("wasm release", wasm(module, WasmBuildOptions { release: true, ..WasmBuildOptions::default() })),
        ("wasm size", wasm(module, WasmBuildOptions { opt_size: true, ..WasmBuildOptions::default() })),
        ("wasm --proofs", wasm(module, WasmBuildOptions { proved_facts: facts, ..WasmBuildOptions::default() })),
    ]
}

#[test]
fn release_and_proofs_wasm_are_smaller_than_dev() {
    let module = check_sal(SRC);
    let builds = wasm_builds(&module);
    let sizes: Vec<(&str, usize)> = builds.iter().map(|(t, b)| (*t, b.len())).collect();
    println!("wave4c .wasm sizes: {sizes:?}");
    let dev = sizes[0].1;
    for (tag, n) in &sizes[1..] {
        assert!(*n < dev, "{tag} ({n} B) must be smaller than the dev build ({dev} B)");
    }
    let only_wide = check_sal("function wideLoop(n: Int) returns Int\n  var s = 0\n  for i in 0..n\n    s = s + i\n  end\n  return s\nend\n");
    let (d, r) = (wasm(&only_wide, WasmBuildOptions::default()), wasm(&only_wide, WasmBuildOptions { release: true, ..WasmBuildOptions::default() }));
    assert_eq!(d, r, "nothing provable to narrow: the release module is byte-identical");
}

fn jit_outcomes(module: &Module, cases: &[(&str, i64)]) -> Vec<NativeOutcome> {
    let jit = compile_module_native(module).unwrap_or_else(|e| panic!("JIT: {e}"));
    cases
        .iter()
        .map(|(f, x)| {
            let _guard = lock_and_reset();
            match jit.call_i64(f, &[*x]) {
                Ok(v) => NativeOutcome::Value(v),
                Err(JitError::RuntimeTrap { .. }) => NativeOutcome::Trap,
                Err(e) => panic!("JIT {f}({x}): {e}"),
            }
        })
        .collect()
}

/// Every WASM build and LLVM `-O3` / `-Oz` / `-O3 --proofs` returns `want` (the JIT) on `cases`.
fn assert_backend_parity(module: &Module, cases: &[(&str, i64)], want: &[NativeOutcome], dir_tag: &str) {
    if node_available() {
        for (tag, bytes) in wasm_builds(module) {
            for ((f, x), w) in cases.iter().zip(want) {
                let _guard = lock_and_reset();
                let got = match run_wasm_with_runtime(&bytes, f, &[*x]) {
                    Ok(v) => NativeOutcome::Value(v),
                    Err(WasmError::Trap { .. }) => NativeOutcome::Trap,
                    Err(e) => panic!("{tag} {f}({x}): {e}"),
                };
                assert_eq!(got, *w, "{tag} {f}({x}) diverged from the JIT");
            }
        }
    } else {
        eprintln!("skipping WASM parity: node not found");
    }
    if find_clang().is_none() {
        eprintln!("skipping LLVM parity: no clang found");
        return;
    }
    let dir = TempDir::new(dir_tag);
    let pairs: Vec<(&str, &[i64])> = cases.iter().map(|(f, x)| (*f, std::slice::from_ref(x))).collect();
    let c_main = c_harness(&pairs, false);
    let builds = [("llvm_o3", LlvmOptLevel::O3, None), ("llvm_oz", LlvmOptLevel::Oz, None), ("llvm_o3_proofs", LlvmOptLevel::O3, Some(honest_facts(module)))];
    for (tag, opt, facts) in builds {
        let options = LlvmBuildOptions { opt, proved_facts: facts, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{tag}: {e}"));
        let exe = link_object(dir.path(), tag, &art.object_bytes, &c_main, false);
        for (idx, ((f, x), w)) in cases.iter().zip(want).enumerate() {
            assert_eq!(run_native_case(&exe, idx), *w, "{tag} {f}({x}) diverged from the JIT");
        }
    }
}

#[test]
fn narrowed_builds_match_the_jit_bit_for_bit_on_edge_values() {
    let module = check_sal(SRC);
    let want = jit_outcomes(&module, CASES);
    let expect = |f: &str, x: i64| CASES.iter().position(|c| *c == (f, x)).map(|i| want[i]);
    assert_eq!(expect("edges", I32_MAX), Some(NativeOutcome::Value(I32_MAX + 47 + 7 * 23_647)), "edges(i32::MAX) on the JIT");
    assert_eq!(expect("edges", I32_MAX + 1), Some(NativeOutcome::Trap), "outside `requires`");
    assert_eq!(expect("square2", I32_MIN), Some(NativeOutcome::Trap), "2^62 * 2 overflows Int64");
    assert_eq!(expect("square2", I32_MAX), Some(NativeOutcome::Value(2 * I32_MAX * I32_MAX)));
    assert_backend_parity(&module, CASES, &want, "wave4c_parity");
}

/// The Neon audit counterexamples: `%` never claims `l % r == l` unless `l < r` always (P0-1),
/// a `for` head reads `i == end` on exit and `i == start` on an empty range (P0-2), and a
/// `requires` check never relies on a later `requires` (P0-3).
const NEON: &str = "record Bx\n  x: Int\nend\n\n\
function remDivzero(r: Int) returns Int\n  requires r >= 50 and r <= 200\n  let x = 100 % r\n  let q = 1000 / x\n  return q\nend\n\n\
function remOverflow(r: Int) returns Int\n  requires r >= 50 and r <= 200\n  let x = 100 % r\n  let y = -2147483648 + (x - 100)\n  return y\nend\n\n\
function invExitUb(k: Int) returns Int\n  var s = 0\n  for i in 2147483646..2147483647\n    invariant i + 1 >= 0\n    s = s + 1\n  end\n  return s + k\nend\n\n\
function invEmptyUb(a: Int) returns Int\n  requires a >= 2147483646 and a <= 2147483647\n  var s = 0\n  for i in a..10\n    invariant i + 1 >= 0\n    s = s + 1\n  end\n  return s\nend\n\n\
function reqDivzero(n: Int) returns Int\n  requires Bx(x: 100 / n).x >= 0\n  requires n >= 1 and n <= 10\n  return n\nend\n";

const NEON_CASES: &[(&str, i64)] = &[
    ("remDivzero", 50), ("remDivzero", 100), ("remDivzero", 200), ("remOverflow", 50), ("remOverflow", 100), ("remOverflow", 150),
    ("invExitUb", 0), ("invEmptyUb", I32_MAX - 1), ("invEmptyUb", I32_MAX),
    ("reqDivzero", 0), ("reqDivzero", 1), ("reqDivzero", 10), ("reqDivzero", 11),
];

#[test]
fn neon_counterexamples_trap_and_compute_exactly_like_the_jit() {
    let module = check_sal(NEON);
    let want = jit_outcomes(&module, NEON_CASES);
    let expect = |f: &str, x: i64| NEON_CASES.iter().position(|c| *c == (f, x)).map(|i| want[i]);
    assert_eq!(expect("remDivzero", 100), Some(NativeOutcome::Trap), "1000 / (100 % 100) divides by zero");
    assert_eq!(expect("remOverflow", 100), Some(NativeOutcome::Value(-2_147_483_748)), "-2^31 + (0 - 100) is exact in Int64");
    assert_eq!(expect("invExitUb", 0), Some(NativeOutcome::Value(1)), "the exit head sees i + 1 == 2^31 >= 0");
    assert_eq!(expect("invEmptyUb", I32_MAX), Some(NativeOutcome::Value(0)), "the empty-range head sees i + 1 == 2^31 >= 0");
    assert_eq!(expect("reqDivzero", 0), Some(NativeOutcome::Trap), "`100 / n` runs before `requires n >= 1`");
    for facts in [None, Some(honest_facts(&module))] {
        let ir = llvm_ir(&module, facts);
        let req = fn_ir_body(&ir, "reqDivzero");
        assert!(req.contains(&format!("@.sal.trap(i32 {TRAP_DIV_ZERO})")), "`100 / n` keeps its TRAP_DIV_ZERO check:\n{req}");
    }
    assert_backend_parity(&module, NEON_CASES, &want, "wave4c_neon");
}

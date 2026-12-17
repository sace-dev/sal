//! Wave 4D certified pure loop fusion on the native backends: a certified 2-stage (and 3-stage)
//! pure array pipeline built with `--proofs` loses its intermediate array (no `alloca [N x i8]`,
//! `memset` or array GEP in LLVM IR; one `loop` and fewer stores in the `--release` `.wasm`)
//! and computes bit-identical results on the Cranelift JIT, LLVM `-O3` / `-Oz` and WASM.
//! Escaping arrays, `arr[i + 1]`, `break`, differing bounds and unproved (possibly trapping)
//! loops keep their array, and the unproved loop traps identically everywhere.

mod common;

use common::native::{NativeOutcome, c_harness, link_object, run_native_case};
use common::range_cases::range_fn_ir;
use common::{TempDir, check_sal, lock_and_reset, node_available};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::spec::lower_module_to_spec_mir;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::wasm::run_wasm_with_runtime;
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, WasmBuildOptions, WasmError, compile_module_llvm_object, compile_module_native, compile_module_wasm_with_options};

/// Safe on every input: `& 255` / `& 15` keep every product tiny.
const PIPE: &str = "function fusePipe(n: Int, k: Int) returns Int
  effects none
do
  var tmp: Array<Int, 8> = [0; 8]
  for i in 0..8
    arraySet(edit tmp, i, (i & 7) * 3 + (n & 255))
  end
  var acc = 0
  for i in 0..8
    acc = acc + arrayGet(tmp, i) * (k & 15)
  end
  return acc
end
";

/// Three stages, `tmp` -> `sq` -> sum, all safe.
const THREE: &str = "function fuseThree(n: Int, k: Int) returns Int
  effects none
do
  var tmp: Array<Int, 16> = [0; 16]
  var sq: Array<Int, 16> = [0; 16]
  for i in 0..16
    arraySet(edit tmp, i, (n & 1023) + i)
  end
  for i in 0..16
    arraySet(edit sq, i, arrayGet(tmp, i) * ((k & 7) + 1))
  end
  var acc = 0
  for i in 0..16
    acc = acc + arrayGet(sq, i)
  end
  return acc
end
";

/// `* k` can overflow: never certified, so never fused, and it traps the same everywhere.
const TRAPPY: &str = "function fuseTrap(n: Int, k: Int) returns Int
  effects none
do
  var tmp: Array<Int, 8> = [0; 8]
  for i in 0..8
    arraySet(edit tmp, i, (n & 255) + i)
  end
  var acc = 0
  for i in 0..8
    acc = acc + arrayGet(tmp, i) * k
  end
  return acc
end
";

const ARGS: [[i64; 2]; 6] = [[0, 0], [1, 1], [7, 3], [-5, 15], [i64::MAX, i64::MIN], [1000, -1]];

/// Certified facts for every site of every function `FIR` lowers, except functions in `skip`.
fn certified(module: &Module, skip: &[&str]) -> ProvedFacts {
    let (fir, _) = lower_spec_to_fir_partial(&lower_module_to_spec_mir(module, None).expect("spec MIR"));
    let mut out = ProvedFacts::default();
    for f in fir.functions.iter().filter(|f| !skip.contains(&f.name.as_str())) {
        let sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    out
}

fn llvm_opts(facts: &ProvedFacts, opt: LlvmOptLevel) -> LlvmBuildOptions {
    LlvmBuildOptions { opt, proved_facts: Some(facts.clone()), ..LlvmBuildOptions::default() }
}

/// The LLVM IR body of `name` built with `facts`.
fn fused_ir(module: &Module, facts: &ProvedFacts, name: &str) -> String {
    let ir = emit_module_llvm_ir_with(module, &llvm_opts(facts, LlvmOptLevel::O3)).unwrap_or_else(|e| panic!("LLVM IR: {e}")).0;
    range_fn_ir(&ir, name).to_owned()
}

/// `true` when the IR still materializes a stack array (alloca, zero fill, element GEP).
fn ir_keeps_array(f: &str) -> bool {
    f.contains("alloca [") || f.contains("llvm.memset") || f.contains("getelementptr")
}

fn wasm(module: &Module, facts: &ProvedFacts, release: bool) -> Vec<u8> {
    let opts = WasmBuildOptions { release, proved_facts: Some(facts.clone()), ..WasmBuildOptions::default() };
    compile_module_wasm_with_options(module, opts).unwrap_or_else(|e| panic!("WASM: {e}")).bytes
}

fn uleb(b: &[u8], pos: &mut usize) -> u64 {
    let (mut v, mut shift) = (0u64, 0u32);
    loop {
        let byte = b[*pos];
        *pos += 1;
        v |= u64::from(byte & 0x7F) << shift;
        if byte & 0x80 == 0 {
            return v;
        }
        shift += 7;
    }
}

/// `(loop, store)` opcode counts over every function body of a WASM 1.0 module.
fn fuse_wasm_ops(bytes: &[u8]) -> (usize, usize) {
    let mut pos = 8;
    let (mut loops, mut stores) = (0, 0);
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = usize::try_from(uleb(bytes, &mut pos)).expect("len");
        let end = pos + len;
        if id == 10 {
            let mut p = pos;
            for _ in 0..uleb(bytes, &mut p) {
                let body_end = usize::try_from(uleb(bytes, &mut p)).expect("size") + p;
                for _ in 0..uleb(bytes, &mut p) {
                    uleb(bytes, &mut p);
                    p += 1;
                }
                while p < body_end {
                    let op = bytes[p];
                    p += 1;
                    loops += usize::from(op == 0x03);
                    stores += usize::from((0x36..=0x3E).contains(&op));
                    match op {
                        0x02..=0x04 | 0x3F | 0x40 => p += 1,
                        0x0C | 0x0D | 0x10 | 0x20..=0x24 | 0x41 | 0x42 => {
                            uleb(bytes, &mut p);
                        }
                        0x11 | 0x28..=0x3E => {
                            uleb(bytes, &mut p);
                            uleb(bytes, &mut p);
                        }
                        0x0E => {
                            for _ in 0..=uleb(bytes, &mut p) {
                                uleb(bytes, &mut p);
                            }
                        }
                        0x43 => p += 4,
                        0x44 => p += 8,
                        _ => {}
                    }
                }
                assert_eq!(p, body_end, "WASM body decode desynced");
            }
        }
        pos = end;
    }
    (loops, stores)
}

#[test]
fn llvm_proofs_build_drops_the_intermediate_array() {
    for (src, name) in [(PIPE, "fusePipe"), (THREE, "fuseThree")] {
        let module = check_sal(src);
        let fused = fused_ir(&module, &certified(&module, &[]), name);
        eprintln!("--- {name} fused LLVM IR ---\n{fused}");
        assert!(!ir_keeps_array(&fused), "{name}: intermediate array survived:\n{fused}");
        // Without proofs nothing is fused: the array is allocated, zeroed and indexed.
        let plain = emit_module_llvm_ir_with(&module, &LlvmBuildOptions::default()).unwrap_or_else(|e| panic!("{e}")).0;
        let plain = range_fn_ir(&plain, name);
        assert!(plain.contains("alloca [") && plain.contains("llvm.memset") && plain.contains("getelementptr"), "{plain}");
    }
}

#[test]
fn wasm_release_proofs_build_has_one_loop_and_no_array_stores() {
    // Runtime helper loops every module of this shape carries (frame / trap helpers).
    let none = check_sal("function fuseNone(n: Int, k: Int) returns Int\n  effects none\ndo\n  return n & k\nend\n");
    let (helpers, _) = fuse_wasm_ops(&wasm(&none, &certified(&none, &[]), true));
    for (src, name, stages) in [(PIPE, "fusePipe", 2), (THREE, "fuseThree", 3)] {
        let module = check_sal(src);
        let facts = certified(&module, &[]);
        let (fused, dev) = (wasm(&module, &facts, true), wasm(&module, &facts, false));
        let ((fl, fs), (dl, ds)) = (fuse_wasm_ops(&fused), fuse_wasm_ops(&dev));
        eprintln!("{name}: release --proofs {} B, {fl} loop(s), {fs} store(s); dev --proofs {} B, {dl} loop(s), {ds} store(s); helpers {helpers}", fused.len(), dev.len());
        assert_eq!(fl, helpers + 1, "{name}: the whole pipeline must be one loop");
        assert!(dl >= helpers + stages, "{name}: the dev build keeps every stage");
        assert!(fs < ds && fused.len() < dev.len(), "{name}: the array stores must be gone");
    }
}

/// `name(args)` on the JIT (unfused reference) as a value or a trap.
fn jit_case(module: &Module, name: &str, args: &[i64]) -> NativeOutcome {
    let jit = compile_module_native(module).expect("JIT");
    let _guard = lock_and_reset();
    match jit.call_i64(name, args) {
        Ok(v) => NativeOutcome::Value(v),
        Err(JitError::RuntimeTrap { .. }) => NativeOutcome::Trap,
        Err(e) => panic!("JIT {name}{args:?}: {e}"),
    }
}

/// Every `ARGS` case of `name` agrees on the JIT, LLVM `-O3` / `-Oz` and release WASM, all built
/// with `facts` (WASM and LLVM skipped without Node / clang).
fn assert_parity(src: &str, name: &str, facts_skip: &[&str]) -> Vec<NativeOutcome> {
    let module = check_sal(src);
    let facts = certified(&module, facts_skip);
    let want: Vec<NativeOutcome> = ARGS.iter().map(|a| jit_case(&module, name, a)).collect();
    if node_available() {
        let bytes = wasm(&module, &facts, true);
        for (a, w) in ARGS.iter().zip(&want) {
            let _guard = lock_and_reset();
            let got = match run_wasm_with_runtime(&bytes, name, a) {
                Ok(v) => NativeOutcome::Value(v),
                Err(WasmError::Trap { .. }) => NativeOutcome::Trap,
                Err(e) => panic!("WASM {name}{a:?}: {e}"),
            };
            assert_eq!(got, *w, "WASM {name}{a:?}");
        }
    }
    if find_clang().is_some() {
        let dir = TempDir::new(name);
        let cases: Vec<(&str, &[i64])> = ARGS.iter().map(|a| (name, a.as_slice())).collect();
        let c_main = c_harness(&cases, false);
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &llvm_opts(&facts, opt)).unwrap_or_else(|e| panic!("LLVM {opt:?}: {e}"));
            let exe = link_object(dir.path(), &format!("{name}_{opt:?}"), &art.object_bytes, &c_main, art.needs_sal_runtime());
            for (idx, w) in want.iter().enumerate() {
                assert_eq!(run_native_case(&exe, idx), *w, "LLVM {opt:?} {name}{:?}", ARGS[idx]);
            }
        }
    }
    want
}

#[test]
fn fused_pipelines_are_bit_identical_on_jit_llvm_and_wasm() {
    let pipe = assert_parity(PIPE, "fusePipe", &[]);
    let three = assert_parity(THREE, "fuseThree", &[]);
    eprintln!("fusePipe {pipe:?}\nfuseThree {three:?}");
    assert!(pipe.iter().chain(&three).all(|o| matches!(o, NativeOutcome::Value(_))));
    assert_eq!(pipe[2], NativeOutcome::Value(8 * 3 * 7 + (0..8).map(|i| (i & 7) * 3 * 3).sum::<i64>()));
}

/// Variants of [`PIPE`] that fusion must leave alone.
fn kept_variants() -> Vec<(&'static str, String)> {
    vec![
        ("read after the consumer", PIPE.replace("return acc\n", "return acc + arrayGet(tmp, 3)\n")),
        ("arr[i + 1]", PIPE.replace("0..8", "0..7").replace("arrayGet(tmp, i)", "arrayGet(tmp, i + 1)")),
        ("break in the producer", PIPE.replace("    arraySet(edit tmp", "    if i == 5\n      break\n    end\n    arraySet(edit tmp")),
        ("differing bounds", PIPE.replacen("0..8", "0..7", 1)),
    ]
}

#[test]
fn escaping_shifted_breaking_misaligned_and_unproved_loops_keep_their_array() {
    for (why, src) in kept_variants() {
        let module = check_sal(&src);
        let facts = certified(&module, &[]);
        let ir = fused_ir(&module, &facts, "fusePipe");
        assert!(ir.contains("alloca [") && ir.contains("getelementptr"), "{why}: array must survive:\n{ir}");
        let (fused, dev) = (wasm(&module, &facts, true), wasm(&module, &facts, false));
        assert_eq!(fused, dev, "{why}: release WASM must not fuse");
        assert_parity(&src, "fusePipe", &[]);
    }
    // Unproved: `* k` may overflow, so no fact certifies it and both loops stay.
    let module = check_sal(TRAPPY);
    let facts = certified(&module, &["fuseTrap"]);
    assert!(ir_keeps_array(&fused_ir(&module, &facts, "fuseTrap")));
    assert_eq!(wasm(&module, &facts, true), wasm(&module, &facts, false));
    let got = assert_parity(TRAPPY, "fuseTrap", &["fuseTrap"]);
    assert_eq!(got[4], NativeOutcome::Trap, "{got:?}");
    assert_eq!(got[2], NativeOutcome::Value((0..8).map(|i| (7 + i) * 3).sum()));
}

//! Wave 4A variant thinning (`sal build --release --proofs`, `sal build --target wasm --proofs`):
//! an internal helper certified `ensures isOk(result)` is unboxed to its bare payload, and every
//! `Err` arm of its callers (their error strings included) is gone from the LLVM IR, the native
//! object and the `.wasm`. An unproved `Err` path, forged or stale facts, and an exported
//! `Result` function keep every error arm and the exact ABI, and every build computes exactly
//! what the JIT and the plain builds compute.

mod common;

use common::native::{NativeOutcome, c_harness, link_object, run_native_case};
use common::{TempDir, check_sal, node_available};
use sal_core::ast::Module;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_spec_to_fir_partial;
use sal_mir::spec::lower_module_to_spec_mir;
use sal_native::llvm::{emit_module_llvm_ir_with, find_clang};
use sal_native::wasm::{compile_module_wasm_for_entries_with_options, run_wasm_with_runtime};
use sal_native::{JitError, LlvmBuildOptions, LlvmOptLevel, WasmBuildOptions, WasmError, compile_module_llvm_object, compile_module_native};

/// `half` never returns `Err` under its `requires` (which `run` meets): a square is never `3`
/// modulo 7, a fact LLVM cannot derive on its own, so only the proof removes the `Err` path.
/// `check` really can return `Err`.
const SRC: &str = "\
function half(x: Int) returns Result<Int, Int>
  requires x >= 0 and x <= 1000000
  ensures isOk(result)
do
  if x * x % 7 == 3
    return Err(x)
  end
  return Ok(x / 2)
end
function check(x: Int) returns Result<Int, Int>
do
  if x > 1000
    return Err(x)
  end
  return Ok(x + 1)
end
function run(x: Int) returns Int
do
  if x < 0 or x > 1000000
    return stringLength(\"input out of range\")
  end
  var acc = 0
  match half(x)
    case Ok(v)
      acc = v
    case Err(e)
      acc = e + stringByteAt(\"half failed: unreachable error path\", e % 35)
  end
  match check(acc)
    case Ok(w)
      return acc + w
    case Err(e)
      return e + stringByteAt(\"check failed: value too large\", e % 29)
  end
end
";

/// The dead error string (only `half`'s pruned `Err` arm uses it) and a live one.
const DEAD: &str = "half failed: unreachable error path";

const LIVE: &str = "check failed: value too large";
const INPUTS: &[i64] = &[-5, 0, 1, 7, 999, 2000, 2001, 2003, 5000, 1_000_000, 1_000_001, i64::MAX, i64::MIN];

/// Certified facts for every site of every function `FIR` lowers (all true of [`SRC`]).
fn facts(module: &Module) -> ProvedFacts {
    facts_at(module, FactTrust::Certified)
}

/// The same facts at `trust` (`SmtChecked`: elided only with `--elide=smt`, never thinned on).
fn facts_at(module: &Module, trust: FactTrust) -> ProvedFacts {
    let spec = lower_module_to_spec_mir(module, None).unwrap_or_else(|e| panic!("spec: {e}"));
    let (fir, _) = lower_spec_to_fir_partial(&spec);
    let mut out = ProvedFacts::default();
    for f in &fir.functions {
        let sites = f.sites.iter().map(|s| (s.id, trust)).collect();
        out.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }
    assert!(out.functions.contains_key("half"), "FIR must lower `half`");
    out
}

/// [`facts`] with one flipped bit in `half`'s `FIR` hash.
fn tampered(module: &Module) -> ProvedFacts {
    let mut f = facts(module);
    if let Some(h) = f.functions.get_mut("half") {
        h.fir_hash[0] ^= 1;
    }
    f
}

/// [`facts`] of an edited `half` (stale: the build's `half` is not the one proved).
fn stale() -> ProvedFacts {
    facts(&check_sal(&SRC.replace("Ok(x / 2)", "Ok(x / 2 + 0)")))
}

/// `--release` (`-O3`) options; `smt` is `--elide=smt`.
fn llvm_options(facts: Option<ProvedFacts>, entries: Option<&[&str]>, smt: bool) -> LlvmBuildOptions {
    let entries = entries.map(|e| e.iter().map(|s| (*s).to_string()).collect());
    LlvmBuildOptions { opt: LlvmOptLevel::O3, entries, proved_facts: facts, elide_smt: smt, ..LlvmBuildOptions::default() }
}

fn ir(module: &Module, facts: Option<ProvedFacts>, entries: Option<&[&str]>) -> (String, Vec<String>) {
    emit_module_llvm_ir_with(module, &llvm_options(facts, entries, false)).unwrap_or_else(|e| panic!("LLVM IR: {e}"))
}

/// The `define` line of `name` in `ir`.
fn define<'a>(ir: &'a str, name: &str) -> &'a str {
    let head = format!("@\"{name}\"(");
    ir.lines().find(|l| l.starts_with("define ") && l.contains(&head)).unwrap_or_else(|| panic!("no `{name}` in:\n{ir}"))
}

/// `define <linkage and return type> @"name"(<params>)`: the ABI, without attribute groups.
fn abi<'a>(ir: &'a str, name: &str) -> &'a str {
    let line = define(ir, name);
    line.rfind(')').map_or(line, |end| &line[..=end])
}

fn wasm(module: &Module, facts: Option<ProvedFacts>, entries: Option<&[&str]>) -> Vec<u8> {
    wasm_smt(module, facts, entries, false)
}

fn wasm_smt(module: &Module, facts: Option<ProvedFacts>, entries: Option<&[&str]>, smt: bool) -> Vec<u8> {
    let opts = WasmBuildOptions { release: true, proved_facts: facts, elide_smt: smt, ..WasmBuildOptions::default() };
    compile_module_wasm_for_entries_with_options(module, entries, opts).unwrap_or_else(|e| panic!("WASM: {e}")).bytes
}

fn contains(hay: &[u8], needle: &str) -> bool {
    hay.windows(needle.len()).any(|w| w == needle.as_bytes())
}

/// What `run(x)` computes on one backend (`None` for a trap).
type Outcomes = Vec<Option<i64>>;

fn jit_outcomes(module: &Module) -> Outcomes {
    let jit = compile_module_native(module).unwrap_or_else(|e| panic!("JIT: {e}"));
    INPUTS.iter().map(|&x| {
        let _guard = common::lock_and_reset();
        match jit.call_i64("run", &[x]) {
            Ok(v) => Some(v),
            Err(JitError::RuntimeTrap { .. }) => None,
            Err(e) => panic!("JIT run({x}): {e}"),
        }
    }).collect()
}

/// `run` on a linked native `--release` object (with `facts` for `--proofs`), and its bytes.
fn llvm_outcomes(module: &Module, facts: Option<ProvedFacts>, smt: bool, tag: &str) -> (Outcomes, Vec<u8>) {
    let art = compile_module_llvm_object(module, &llvm_options(facts, Some(&["run"]), smt)).unwrap_or_else(|e| panic!("{tag}: LLVM: {e}"));
    let dir = TempDir::new(&format!("variant_thin_{tag}"));
    let cases: Vec<(&str, &[i64])> = INPUTS.iter().map(|x| ("run", std::slice::from_ref(x))).collect();
    let exe = link_object(dir.path(), tag, &art.object_bytes, &c_harness(&cases, false), art.needs_sal_runtime());
    let outs = (0..INPUTS.len()).map(|i| match run_native_case(&exe, i) {
        NativeOutcome::Value(v) => Some(v),
        NativeOutcome::Trap => None,
    }).collect();
    (outs, art.object_bytes)
}

fn wasm_outcomes(bytes: &[u8]) -> Outcomes {
    INPUTS.iter().map(|&x| {
        let _guard = common::lock_and_reset();
        match run_wasm_with_runtime(bytes, "run", &[x]) {
            Ok(v) => Some(v),
            Err(WasmError::Trap { .. }) => None,
            Err(e) => panic!("WASM run({x}): {e}"),
        }
    }).collect()
}

/// `(params, results)` of the function type of export `name` in a `.wasm` binary.
fn wasm_export_sig(wasm: &[u8], name: &str) -> (Vec<u8>, Vec<u8>) {
    fn leb(b: &[u8], p: &mut usize) -> usize {
        let (mut v, mut s) = (0usize, 0u32);
        loop {
            let x = b[*p];
            *p += 1;
            v |= usize::from(x & 0x7F) << s;
            if x & 0x80 == 0 {
                return v;
            }
            s += 7;
        }
    }
    let (mut types, mut funcs, mut imported, mut export) = (Vec::new(), Vec::new(), 0usize, None);
    let mut pos = 8;
    while pos < wasm.len() {
        let id = wasm[pos];
        pos += 1;
        let len = leb(wasm, &mut pos);
        let (sec, mut p) = (&wasm[pos..pos + len], 0usize);
        pos += len;
        if !matches!(id, 1..=3 | 7) {
            continue;
        }
        for _ in 0..leb(sec, &mut p) {
            match id {
                1 => {
                    p += 1; // 0x60
                    let np = leb(sec, &mut p);
                    let params = sec[p..p + np].to_vec();
                    p += np;
                    let nr = leb(sec, &mut p);
                    types.push((params, sec[p..p + nr].to_vec()));
                    p += nr;
                }
                2 => {
                    for _ in 0..2 {
                        let n = leb(sec, &mut p);
                        p += n;
                    }
                    let kind = sec[p];
                    p += 1;
                    match kind {
                        0 => {
                            leb(sec, &mut p);
                            imported += 1;
                        }
                        1 | 2 => {
                            p += usize::from(kind == 1); // table element type
                            let flags = sec[p];
                            p += 1;
                            leb(sec, &mut p);
                            if flags & 1 == 1 {
                                leb(sec, &mut p);
                            }
                        }
                        _ => p += 2, // global: value type, mutability
                    }
                }
                3 => funcs.push(leb(sec, &mut p)),
                _ => {
                    let n = leb(sec, &mut p);
                    let field = &sec[p..p + n];
                    p += n + 1;
                    let idx = leb(sec, &mut p);
                    if field == name.as_bytes() {
                        export = Some(idx);
                    }
                }
            }
        }
    }
    let idx = export.unwrap_or_else(|| panic!("no export `{name}`")) - imported;
    types[funcs[idx]].clone()
}

#[test]
fn proved_ok_helper_is_unboxed_and_dead_err_strings_are_stripped() {
    let module = check_sal(SRC);
    let (plain, _) = ir(&module, None, Some(&["run"]));
    let (proved, lines) = ir(&module, Some(facts(&module)), Some(&["run"]));
    assert!(lines.iter().any(|l| l.contains("variant-thin: `half` always returns `Ok`: unboxed")), "{lines:?}");
    // `half` returns the bare `Int`; the plain build returns the whole `Result`.
    assert!(define(&proved, "half").contains(" i64 @\"half\"("), "{}", define(&proved, "half"));
    assert!(!define(&plain, "half").contains(" i64 @\"half\"("), "{}", define(&plain, "half"));
    // The dead `Err` arm's string is gone; the unproved `check` keeps its `Err` arm and string.
    assert!(plain.contains(DEAD) && plain.contains(LIVE));
    assert!(!proved.contains(DEAD) && proved.contains(LIVE), "{proved}");
    // An SMT-only `--elide=smt` build drops the same contract checks but never thins.
    let smt = || Some(facts_at(&module, FactTrust::SmtChecked));
    let (unthinned, smt_lines) = emit_module_llvm_ir_with(&module, &llvm_options(smt(), Some(&["run"]), true)).unwrap_or_else(|e| panic!("LLVM IR: {e}"));
    assert!(unthinned.contains(DEAD) && smt_lines.iter().all(|l| !l.contains("variant-thin")), "{smt_lines:?}");
    eprintln!("LLVM IR bytes: plain {} / smt-only (elided, unthinned) {} -> proofs {}", plain.len(), unthinned.len(), proved.len());
    // The same holds for WASM `--proofs`.
    let (wplain, wproved) = (wasm(&module, None, Some(&["run"])), wasm(&module, Some(facts(&module)), Some(&["run"])));
    let wsmt = wasm_smt(&module, smt(), Some(&["run"]), true);
    assert!(contains(&wplain, DEAD) && contains(&wplain, LIVE) && contains(&wsmt, DEAD));
    assert!(!contains(&wproved, DEAD) && contains(&wproved, LIVE));
    assert!(wproved.len() < wsmt.len() && wsmt.len() < wplain.len(), "{} / {} / {}", wplain.len(), wsmt.len(), wproved.len());
    eprintln!("WASM bytes: plain {} / smt-only (elided, unthinned) {} -> proofs {}", wplain.len(), wsmt.len(), wproved.len());
}

#[test]
fn jit_plain_proved_and_wasm_builds_compute_identically() {
    let module = check_sal(SRC);
    let jit = jit_outcomes(&module);
    assert_eq!(jit[0], Some(18), "run(-5) is the length of the rejection message");
    assert_eq!(jit[8], Some(2500 + i64::from(LIVE.as_bytes()[2500 % 29])), "run(5000) takes `check`'s `Err` arm");
    let smt = || facts_at(&module, FactTrust::SmtChecked);
    let builds = [("plain", None, false), ("proofs", Some(facts(&module)), false), ("smt-only", Some(smt()), true), ("tampered", Some(tampered(&module)), false), ("stale", Some(stale()), false)];
    if node_available() {
        for (tag, f, smt) in builds.clone() {
            assert_eq!(wasm_outcomes(&wasm_smt(&module, f, Some(&["run"]), smt)), jit, "WASM {tag}");
        }
    } else {
        eprintln!("skipping WASM runs: node not found");
    }
    if find_clang().is_none() {
        eprintln!("skipping native runs: no clang found");
        return;
    }
    let mut objects = Vec::new();
    for (tag, f, smt) in builds {
        let (outs, obj) = llvm_outcomes(&module, f, smt, tag);
        assert_eq!(outs, jit, "LLVM --release ({tag})");
        assert!(contains(&obj, LIVE), "{tag}: the unproved `Err` arm stays");
        objects.push((tag, obj));
    }
    // The plain build's runtime `ensures` check (and the stale / tampered builds keeping it) lets
    // LLVM kill the arm itself; an SMT-only build drops that check but must not thin on it, so
    // only the certified build has no live `Err` path left for the string.
    let has_dead: Vec<(&str, bool, usize)> = objects.iter().map(|(t, o)| (*t, contains(o, DEAD), o.len())).collect();
    eprintln!("native objects (build, dead string kept, bytes): {has_dead:?}");
    assert!(has_dead.iter().all(|&(t, kept, _)| kept == (t == "smt-only")), "{has_dead:?}");
    let size = |t: &str| has_dead.iter().find(|d| d.0 == t).map_or(0, |d| d.2);
    assert!(size("proofs") < size("smt-only"), "{has_dead:?}");
}

#[test]
fn tampered_and_stale_facts_keep_every_err_arm() {
    let module = check_sal(SRC);
    let (plain, _) = ir(&module, None, Some(&["run"]));
    for (tag, f) in [("tampered", tampered(&module)), ("stale", stale())] {
        let (text, lines) = ir(&module, Some(f.clone()), Some(&["run"]));
        assert!(lines.iter().all(|l| !l.contains("unboxed")), "{tag}: {lines:?}");
        assert!(text.contains(DEAD) && text.contains(LIVE), "{tag}");
        assert_eq!(abi(&text, "half"), abi(&plain, "half"), "{tag}");
        let w = wasm(&module, Some(f), Some(&["run"]));
        assert!(contains(&w, DEAD) && contains(&w, LIVE), "{tag}: WASM");
    }
}

#[test]
fn an_exported_result_function_keeps_its_exact_abi() {
    let module = check_sal(SRC);
    // No `--entry`: every function is exported, so `half` keeps its `Result` return.
    let (plain, _) = ir(&module, None, None);
    let (proved, lines) = ir(&module, Some(facts(&module)), None);
    assert!(lines.iter().all(|l| !l.contains("unboxed")), "{lines:?}");
    for name in ["half", "check", "run"] {
        assert_eq!(abi(&proved, name), abi(&plain, name), "{name}");
    }
    let (wplain, wproved) = (wasm(&module, None, None), wasm(&module, Some(facts(&module)), None));
    for name in ["half", "check", "run"] {
        assert_eq!(wasm_export_sig(&wproved, name), wasm_export_sig(&wplain, name), "WASM {name}");
    }
    if node_available() {
        let jit = jit_outcomes(&module);
        assert_eq!(wasm_outcomes(&wproved), jit, "exported WASM --proofs");
    }
}

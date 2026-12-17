//! End-to-end tests for `sal build --target wasm --proofs <facts>`:
//! - Certified body & contract check elision shrinks `.wasm` bytecode while preserving exact parity.
//! - Tampered signatures, stale FIR hashes, and unproved sibling sites fail closed (still trap).
//! - `target(wasm)` override bodies verify against their own WASM-resolved FIR hashes.

#![forbid(unsafe_code)]

use sal_codegen::wasm::{WasmBuildOptions, compile_module_wasm_with_options, run_wasm_with_runtime};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_wasm_proofs_{tag}_{}_{n}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn sal_cmd(key_file: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.env("SAL_CACHE_KEY_FILE", key_file);
    cmd
}

fn prove_facts(key_file: &Path, sal_path: &Path, facts_path: &Path) {
    let out = sal_cmd(key_file)
        .args(["prove", "--solver", "rust", "--no-cache", "--emit-facts"])
        .arg(facts_path)
        .arg(sal_path)
        .output()
        .expect("run sal prove");
    assert!(
        out.status.success(),
        "sal prove failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn build_wasm(
    key_file: &Path,
    sal_path: &Path,
    out_wasm: &Path,
    proofs: Option<&Path>,
    elide_smt: bool,
    entries: &[&str],
) -> String {
    let mut cmd = sal_cmd(key_file);
    cmd.args(["build", "--target", "wasm"]);
    if let Some(p) = proofs {
        cmd.arg("--proofs").arg(p);
    }
    if elide_smt {
        cmd.arg("--elide=smt");
    }
    for e in entries {
        cmd.args(["--entry", e]);
    }
    cmd.arg(sal_path).arg("-o").arg(out_wasm);
    let out = cmd.output().expect("run sal build --target wasm");
    assert!(
        out.status.success(),
        "sal build --target wasm failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const PROVED_MODULE: &str = r#"
function helperStep(a: Int32, b: Int32, shift: Int32) returns Int32
  requires a >= 0 and a <= 1000
  requires b >= 1 and b <= 1000
  requires shift >= 0 and shift <= 8
  ensures result >= -2000
do
  let sum = a + b
  let diff = sum - a
  let prod = diff * 2
  let quot = prod / b
  let rem = prod % b
  let shifted = (quot << shift) >> shift
  let neg = -shifted
  let narrowed = (a + 1) as Int16
  let widened = narrowed as Int32
  let table: Array<Int32, 4> = [10, 20, 30, 40]
  let idx = a & 3
  let elem = arrayGet(table, idx)
  return elem + widened + rem - neg
end

function boundedDouble(x: Int32) returns Int32
  requires x >= 0 and x <= 1000
  ensures result >= 0 and result <= 2000
do
  return x + x
end

function runEntry(x: Int32) returns Int32
  requires x >= 0 and x <= 500
do
  return helperStep(x, x + 1, 2) + helperStep(x + 10, x + 2, 3) + boundedDouble(x)
end

function unprovedAdd(a: Int32, b: Int32) returns Int32
do
  return a + b
end
"#;

#[test]
fn wasm_proofs_shrinks_binary_preserves_parity_and_keeps_unproved_traps() {
    let dir = scratch_dir("shrink_parity");
    let key_file = dir.join("cache.key");
    let sal_path = dir.join("proved.sal");
    let facts_path = dir.join("proved.facts");
    let plain_wasm = dir.join("plain.wasm");
    let proved_wasm = dir.join("proved.wasm");
    fs::write(&sal_path, PROVED_MODULE).expect("write sal");

    prove_facts(&key_file, &sal_path, &facts_path);

    let _ = build_wasm(&key_file, &sal_path, &plain_wasm, None, false, &["runEntry", "unprovedAdd"]);
    let stdout = build_wasm(&key_file, &sal_path, &proved_wasm, Some(&facts_path), false, &["runEntry", "unprovedAdd"]);
    assert!(
        stdout.contains("helperStep:") && stdout.contains("boundedDouble:") && stdout.contains("runEntry:"),
        "expected elided body checks for helperStep, boundedDouble, and runEntry:\n{stdout}"
    );

    let plain_bytes = fs::read(&plain_wasm).expect("read plain wasm");
    let proved_bytes = fs::read(&proved_wasm).expect("read proved wasm");
    let saved = plain_bytes.len().saturating_sub(proved_bytes.len());
    eprintln!(
        "wasm_proofs sizes: plain={} B, proved={} B (-{} B, -{}%)",
        plain_bytes.len(),
        proved_bytes.len(),
        saved,
        saved * 100 / plain_bytes.len(),
    );
    assert!(
        proved_bytes.len() < plain_bytes.len(),
        "expected --proofs wasm ({} B) to be smaller than plain wasm ({} B)",
        proved_bytes.len(),
        plain_bytes.len()
    );

    for x in [0_i64, 1, 7, 42, 250, 500] {
        let a = run_wasm_with_runtime(&plain_bytes, "runEntry", &[x]).expect("plain run");
        let b = run_wasm_with_runtime(&proved_bytes, "runEntry", &[x]).expect("proved run");
        assert_eq!(a, b, "parity mismatch for x={x}");
    }

    // Exported `requires` on `runEntry` must still trap on out-of-range caller input.
    assert!(run_wasm_with_runtime(&proved_bytes, "runEntry", &[501]).is_err(), "exported requires must still trap");
    // Unproved sibling function must still trap on Int32 overflow.
    assert!(
        run_wasm_with_runtime(&proved_bytes, "unprovedAdd", &[i64::from(i32::MAX), 1]).is_err(),
        "unproved overflow must still trap"
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasm_proofs_tampered_and_stale_facts_fail_closed() {
    let dir = scratch_dir("fail_closed");
    let key_file = dir.join("cache.key");
    let sal_path = dir.join("mod.sal");
    let facts_path = dir.join("mod.facts");
    let tampered_path = dir.join("tampered.facts");
    let plain_wasm = dir.join("plain.wasm");
    let tampered_wasm = dir.join("tampered.wasm");
    let stale_wasm = dir.join("stale.wasm");
    fs::write(&sal_path, PROVED_MODULE).expect("write sal");

    prove_facts(&key_file, &sal_path, &facts_path);
    let _ = build_wasm(&key_file, &sal_path, &plain_wasm, None, false, &["runEntry", "unprovedAdd"]);
    let plain_bytes = fs::read(&plain_wasm).expect("read plain wasm");

    // 1. Tamper MAC -> signature verification fails -> byte-for-byte identical to plain build.
    let mut facts_text = fs::read_to_string(&facts_path).expect("read facts");
    let last = facts_text.pop().expect("non-empty facts");
    let flipped = if last == '0' { '1' } else { '0' };
    facts_text.push(flipped);
    fs::write(&tampered_path, facts_text).expect("write tampered facts");
    let tampered_out = build_wasm(&key_file, &sal_path, &tampered_wasm, Some(&tampered_path), true, &["runEntry", "unprovedAdd"]);
    assert!(tampered_out.contains("signature verification failed"), "unexpected stdout:\n{tampered_out}");
    assert_eq!(fs::read(&tampered_wasm).expect("read tampered"), plain_bytes);

    // 2. Mutate source body -> FIR hash mismatch -> stale facts ignored for edited function.
    let edited_src = PROVED_MODULE.replace("let prod = diff * 2", "let prod = diff * 3");
    fs::write(&sal_path, edited_src).expect("write edited sal");
    let _ = build_wasm(&key_file, &sal_path, &plain_wasm, None, false, &["runEntry", "unprovedAdd"]);
    let stale_out = build_wasm(&key_file, &sal_path, &stale_wasm, Some(&facts_path), false, &["runEntry", "unprovedAdd"]);
    assert!(!stale_out.contains("helperStep:"), "stale helperStep must elide nothing:\n{stale_out}");
    assert_eq!(
        run_wasm_with_runtime(&fs::read(&stale_wasm).expect("read stale"), "runEntry", &[7]).expect("run stale"),
        run_wasm_with_runtime(&fs::read(&plain_wasm).expect("read edited plain"), "runEntry", &[7]).expect("run edited plain"),
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasm_proofs_respects_target_wasm_override() {
    let dir = scratch_dir("target_override");
    let key_file = dir.join("cache.key");
    let sal_path = dir.join("override.sal");
    let facts_path = dir.join("override.facts");
    let plain_wasm = dir.join("plain.wasm");
    let proved_wasm = dir.join("proved.wasm");
    let src = r#"
function pick(x: Int32) returns Int32
  requires x >= 0 and x <= 100
  ensures result >= 0 and result <= 200
default
  return x + 1
target(wasm)
  return x + 50
end
"#;
    fs::write(&sal_path, src).expect("write override sal");
    prove_facts(&key_file, &sal_path, &facts_path);
    let _ = build_wasm(&key_file, &sal_path, &plain_wasm, None, false, &["pick"]);
    let stdout = build_wasm(&key_file, &sal_path, &proved_wasm, Some(&facts_path), false, &["pick"]);
    assert!(
        stdout.contains("pick: 1 body check(s)"),
        "expected target(wasm) body check to elide:\n{stdout}"
    );
    let plain_bytes = fs::read(&plain_wasm).expect("read plain");
    let proved_bytes = fs::read(&proved_wasm).expect("read proved");
    eprintln!("target(wasm) override sizes: plain={} B, proved={} B", plain_bytes.len(), proved_bytes.len());
    assert!(proved_bytes.len() < plain_bytes.len(), "expected smaller target(wasm) binary");
    assert_eq!(run_wasm_with_runtime(&proved_bytes, "pick", &[10]).expect("run proved"), 60);
    assert!(run_wasm_with_runtime(&proved_bytes, "pick", &[101]).is_err(), "requires must still trap");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn wasm_proofs_elides_certified_contracts_and_keeps_exported_requires() {
    let src = r#"
function innerStep(a: Int32, b: Int32) returns Int32
  requires a >= 0 and a <= 1000
  requires b >= 1 and b <= 1000
  ensures result >= 1 and result <= 2000
do
  return a + b
end

function outerEntry(x: Int32) returns Int32
  requires x >= 0 and x <= 500
  ensures result >= 1 and result <= 2000
do
  return innerStep(x, x + 1)
end
"#;
    let module = sal_core::parse_module(src).expect("parse");
    sal_core::check_module(&module).expect("check");
    let spec = sal_mir::spec::lower_module_to_spec_mir(&module, Some(&["outerEntry"])).expect("spec");
    let (fir, skipped) = sal_mir::fir::lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "expected clean FIR lowering");

    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let sites = f.sites.iter().map(|s| (s.id, FactTrust::Certified)).collect();
        facts.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites });
    }

    let (report, body_lines) = sal_codegen::wasm::proofs::proved_report(&module, &facts, Some(&["outerEntry"]), false).expect("report");
    assert!(report.elided.iter().any(|s| s == "innerStep requires 0"), "expected internal requires elided: {:?}", report.elided);
    assert!(report.elided.iter().any(|s| s == "innerStep ensures 0"), "expected innerStep ensures elided: {:?}", report.elided);
    assert!(report.elided.iter().any(|s| s == "outerEntry ensures 0"), "expected outerEntry ensures elided: {:?}", report.elided);
    assert!(!report.elided.iter().any(|s| s.starts_with("outerEntry requires")), "exported requires must NOT elide: {:?}", report.elided);
    assert!(!body_lines.is_empty(), "expected certified body checks elided");

    let plain = compile_module_wasm_with_options(&module, WasmBuildOptions::default()).expect("plain wasm");
    let proved = compile_module_wasm_with_options(
        &module,
        WasmBuildOptions { proved_facts: Some(facts), ..WasmBuildOptions::default() },
    )
    .expect("proved wasm");
    eprintln!("certified contract+body sizes: plain={} B, proved={} B", plain.bytes.len(), proved.bytes.len());
    assert!(proved.bytes.len() < plain.bytes.len(), "expected smaller proved wasm");
    for x in [0_i64, 5, 250, 500] {
        assert_eq!(
            run_wasm_with_runtime(&plain.bytes, "outerEntry", &[x]).expect("plain"),
            run_wasm_with_runtime(&proved.bytes, "outerEntry", &[x]).expect("proved"),
        );
    }
    assert!(run_wasm_with_runtime(&proved.bytes, "outerEntry", &[501]).is_err(), "exported requires must still trap");
}

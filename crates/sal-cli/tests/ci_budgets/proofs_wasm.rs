//! Batch C2: `sal build --target wasm --proofs` size budget.
//!
//! `proofs_math.sal` is a bounded-arithmetic kernel: `mathLane` (`+ - * / %`, `>>`), `mathBlend` (an
//! `Array<Int, 8>` tap window read and rewritten at computed indices), `mathWindow` (reads from a
//! `[0; 16]` sample array) and the export `mathKernel(seed, k)`. Ranges come from `requires`
//! only, and nothing allocates. `sal prove --solver rust` (Tier 0, no external solver)
//! certifies every body check. The gate asserts the `.wasm` shrinks by at least
//! [`MIN_WASM_SHRINK_PCT`] and adds 0 bytes of static memory, and that the proved build computes
//! exactly what the plain build computes and still traps on out-of-range input.

use super::path_str;
use sal_codegen::wasm::run_wasm_with_runtime;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// Minimum `.wasm` size reduction, in percent, that `--proofs` must deliver on `proofs_math`.
const MIN_WASM_SHRINK_PCT: usize = 40;

/// WebAssembly section ids that fix a module's imports and static memory footprint:
/// import (2), memory (5), global (6) and data (11).
const FOOTPRINT_SECTIONS: &[u8] = &[2, 5, 6, 11];

fn budget_fixture(name: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/budget").join(name)
}

/// Unsigned LEB128 at `*pos`, advancing `pos`.
fn read_leb(bytes: &[u8], pos: &mut usize) -> usize {
    let mut value = 0_usize;
    for shift in (0..35).step_by(7) {
        let byte = *bytes.get(*pos).expect("LEB128 inside the module");
        *pos += 1;
        value |= usize::from(byte & 0x7f) << shift;
        if byte & 0x80 == 0 {
            return value;
        }
    }
    panic!("LEB128 longer than 5 bytes");
}

// @sace-calls read_leb
/// The `(id, payload)` of every footprint section of a WebAssembly 1.0 module, in order.
fn footprint(bytes: &[u8]) -> Vec<(u8, Vec<u8>)> {
    assert!(bytes.starts_with(b"\0asm\x01\0\0\0"), "not a WebAssembly 1.0 module");
    let (mut pos, mut out) = (8, Vec::new());
    while pos < bytes.len() {
        let id = bytes[pos];
        pos += 1;
        let len = read_leb(bytes, &mut pos);
        let payload = bytes.get(pos..pos + len).expect("section inside the module");
        if FOOTPRINT_SECTIONS.contains(&id) {
            out.push((id, payload.to_vec()));
        }
        pos += len;
    }
    out
}

/// `sal <args>` with a per-test facts MAC key, asserting success; returns stdout.
fn sal_wasm(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "sal {args:?} failed\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    stdout
}

// @sace-calls sal_wasm
// @sace-calls footprint
/// Tier-0-prove `fixture`, build its `entry` plain and with `--proofs`, and check the size and
/// footprint gates; returns `(plain, proved)` module bytes.
fn plain_and_proved(fixture: &str, entry: &str) -> (Vec<u8>, Vec<u8>) {
    let tmp = super::common::TempDir::new("proofs_wasm");
    let (src, facts) = (budget_fixture(fixture), tmp.0.join("m.facts"));
    sal_wasm(&tmp.0, &["prove", "--solver", "rust", "--no-cache", "--emit-facts", path_str(&facts), path_str(&src)]);
    let plain_out = sal_wasm(&tmp.0, &["build", "--target", "wasm", "--entry", entry, path_str(&src), "-o", "plain.wasm"]);
    let proofs_out = sal_wasm(&tmp.0, &["build", "--target", "wasm", "--proofs", path_str(&facts), "--entry", entry, path_str(&src), "-o", "proved.wasm"]);
    assert!(!plain_out.contains("elided"), "{fixture}: a plain build must not consult facts:\n{plain_out}");
    assert!(proofs_out.contains(&format!("{entry}: ")), "{fixture}: expected elided {entry} body checks:\n{proofs_out}");
    let plain = fs::read(tmp.0.join("plain.wasm")).expect("read plain.wasm");
    let proved = fs::read(tmp.0.join("proved.wasm")).expect("read proved.wasm");
    let saved = plain.len().saturating_sub(proved.len());
    println!("[budget] proofs_wasm {fixture}: {} -> {} bytes (-{saved}, -{}%)", plain.len(), proved.len(), saved * 100 / plain.len());
    assert!(proved.len() < plain.len(), "{fixture}: --proofs wasm {} bytes >= plain {} bytes", proved.len(), plain.len());
    assert_eq!(footprint(&proved), footprint(&plain), "{fixture}: --proofs changed imports, memory, globals or data");
    (plain, proved)
}

// @sace-calls plain_and_proved
/// Baseline (2026-12-17, sandbox, debug `sal`): 5005 -> 1643 bytes (-67%); Tier 0 proves every
/// body site (144 of 165 obligations; the other 21 are callee `requires` at call sites).
#[test]
fn proofs_wasm_math_shrinks_by_budget_with_parity() {
    let (plain, proved) = plain_and_proved("proofs_math.sal", "mathKernel");
    let pct = (plain.len() - proved.len()) * 100 / plain.len();
    assert!(pct >= MIN_WASM_SHRINK_PCT, "--proofs saved {pct}%, budget >= {MIN_WASM_SHRINK_PCT}%");
    for seed in [0_i64, 1, 4095, 65535, 65536, 524_287, 1_048_575] {
        for k in [0_i64, 1, 7, 99, 200] {
            let want = run_wasm_with_runtime(&plain, "mathKernel", &[seed, k]).expect("plain mathKernel");
            assert_eq!(run_wasm_with_runtime(&proved, "mathKernel", &[seed, k]).expect("proved mathKernel"), want, "mathKernel({seed}, {k})");
        }
    }
    for args in [[1_048_576, 0], [-1, 0], [0, 201]] {
        assert!(run_wasm_with_runtime(&proved, "mathKernel", &args).is_err(), "exported requires must still trap on {args:?}");
    }
}

// @sace-calls plain_and_proved
/// The zero-alloc D4 `kernel.sal` fixture: `--proofs` shrinks it with 0 extra static memory.
/// Baseline (2026-12-17, sandbox): 1352 -> 993 bytes (-26%).
#[test]
fn proofs_wasm_zero_alloc_kernel_adds_no_memory() {
    let (plain, proved) = plain_and_proved("kernel.sal", "kernel");
    for seed in [0_i64, 1, 65_535, 999_999] {
        let want = run_wasm_with_runtime(&plain, "kernel", &[seed]).expect("plain kernel");
        let got = run_wasm_with_runtime(&proved, "kernel", &[seed]).expect("proved kernel");
        assert_eq!(got, want, "kernel({seed})");
    }
}

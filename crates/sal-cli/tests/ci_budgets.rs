//! SAL 1.1.4 Track D4: CI binary-size and compile-speed budget gates.
//!
//! Each gate prints its measurement before it asserts, and asserts a floor as well as the
//! budget, so a broken build cannot pass by producing nothing. `-g` is off everywhere.
//! Budgets are the constants below: raising one needs a recorded justification in the commit.
//! Baselines are recorded per test (sandbox host: `x86_64` Ubuntu, bundled clang 23.1.1).

use sal_codegen::llvm::{LlvmOptLevel, emit_mir_llvm_ir, find_clang};
use sal_codegen::lower_module_to_mir;
use sal_core::{check_module_native, parse_module};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

#[cfg(unix)]
use std::os::unix::fs::PermissionsExt as _;

/// `sal build --target wasm --entry kernel` output, in bytes (exclusive upper bound).
const WASM_BUDGET_BYTES: u64 = 2048;

/// Summed `.text` / `.text.*` section bytes of the `-Oz` object, per target (exclusive).
const MCU_TEXT_BUDGET_BYTES: u64 = 1536;

/// Generated module size for the compile-speed gate.
const COMPILE_SYMBOLS: usize = 10_000;

/// Median wall time of parse + check + `lower_module_to_mir` + `emit_mir_llvm_ir`. The
/// unoptimized `cargo test` build is also well inside it, so both profiles share one budget.
const COMPILE_BUDGET: Duration = Duration::from_secs(10);

/// Below this the pipeline did no real work (see `release_compile_10k_symbols`).
const COMPILE_FLOOR: Duration = Duration::from_millis(50);

/// Wall time of one `sal check` or plain `sal build --target wasm` process on the generated
/// fast-path module. Debug and release `sal` share it (see `fast_path_launches_no_prover`).
const FAST_PATH_BUDGET: Duration = Duration::from_secs(5);

/// Generated module size for the fast-path firewall gate.
const FAST_PATH_SYMBOLS: usize = 1_000;

/// Prover binaries the fast path must never launch, by `PATH` name.
const PROVER_SHIMS: &[&str] = &["z3", "bitwuzla", "cvc5", "lean", "lake", "elan"];

/// The size fixture: a checked 16-bit LCG `mix` fills a fixed `Array<Int, 16>` window, then
/// an 8-tap FIR (`Array<Int, 8>` taps) filters it. Its one export is `kernel(seed)`. It uses
/// no heap, and every `+` / `*` is overflow-checked. SACE stores the `.sal` in canonical
/// form, which keeps no comments, so this doc comment describes the fixture instead.
fn kernel_path() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/budget/kernel.sal")
}

/// Run `sal <args>` in `dir`, asserting success; returns stdout.
fn sal(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).output().expect("run sal");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "sal {args:?} failed\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    stdout
}

fn le_uint(bytes: &[u8], off: usize, width: usize) -> u64 {
    let field = bytes.get(off..off + width).expect("ELF field inside the file");
    field.iter().rev().fold(0, |acc, &b| (acc << 8) | u64::from(b))
}

fn to_usize(v: u64) -> usize {
    usize::try_from(v).expect("ELF offset fits usize")
}

/// Section `(name, size)` pairs of a little-endian ELF32 / ELF64 relocatable object.
fn elf_sections(bytes: &[u8]) -> Vec<(String, u64)> {
    assert!(bytes.starts_with(b"\x7fELF"), "not an ELF object");
    assert_eq!(bytes.get(5), Some(&1), "only little-endian ELF is supported");
    let wide = match bytes.get(4) {
        Some(1) => false,
        Some(2) => true,
        other => panic!("unknown ELF class {other:?}"),
    };
    // (e_shoff, e_shentsize, e_shnum, e_shstrndx) header offsets, then
    // (sh_offset, sh_size) offsets inside a section header and the address width.
    let (shoff, entsize, shnum, strndx) = if wide { (0x28, 0x3A, 0x3C, 0x3E) } else { (0x20, 0x2E, 0x30, 0x32) };
    let (off_at, size_at, w) = if wide { (0x18, 0x20, 8) } else { (0x10, 0x14, 4) };
    let table = to_usize(le_uint(bytes, shoff, w));
    let entsize = to_usize(le_uint(bytes, entsize, 2));
    let count = to_usize(le_uint(bytes, shnum, 2));
    let header = |i: usize| table + i * entsize;
    let strtab = to_usize(le_uint(bytes, header(to_usize(le_uint(bytes, strndx, 2))) + off_at, w));
    (0..count)
        .map(|i| {
            let start = strtab + to_usize(le_uint(bytes, header(i), 4));
            let name = bytes.get(start..).expect("section name inside the file");
            let end = name.iter().position(|&b| b == 0).expect("NUL-terminated section name");
            (String::from_utf8_lossy(&name[..end]).into_owned(), le_uint(bytes, header(i) + size_at, w))
        })
        .collect()
}

/// Bytes in `.text` plus every `-ffunction-sections` `.text.<fn>` section.
fn text_bytes(sections: &[(String, u64)]) -> u64 {
    sections.iter().filter(|(name, _)| name == ".text" || name.starts_with(".text.")).map(|(_, size)| size).sum()
}

/// Cross-check against binutils `size -A` (same section naming) when it is installed.
fn binutils_text_bytes(obj: &Path) -> Option<u64> {
    let out = Command::new("size").arg("-A").arg(obj).output().ok().filter(|o| o.status.success())?;
    let listing = String::from_utf8_lossy(&out.stdout).into_owned();
    let rows = listing.lines().filter_map(|line| {
        let mut cols = line.split_whitespace();
        let name = cols.next()?;
        let size = cols.next()?.parse::<u64>().ok()?;
        (name == ".text" || name.starts_with(".text.")).then_some(size)
    });
    Some(rows.sum())
}

// @sace-calls elf_sections
// @sace-calls text_bytes
// @sace-calls binutils_text_bytes
/// Measure one `-Oz` object against the MCU budget; returns its `.text` bytes.
fn assert_text_budget(label: &str, obj: &Path) -> u64 {
    let bytes = fs::read(obj).expect("read object");
    let sections = elf_sections(&bytes);
    let text = text_bytes(&sections);
    println!("[budget] mcu_text_under_1_5kb {label}: .text = {text} bytes (budget < {MCU_TEXT_BUDGET_BYTES}) sections = {sections:?}");
    if let Some(binutils) = binutils_text_bytes(obj) {
        assert_eq!(binutils, text, "{label}: in-test ELF parser disagrees with `size -A`");
    }
    assert!(text > 0, "{label}: empty .text: the kernel was not compiled");
    assert!(text < MCU_TEXT_BUDGET_BYTES, "{label}: .text {text} bytes >= budget {MCU_TEXT_BUDGET_BYTES}");
    text
}

/// Baseline (2026-12-14, sandbox): 1315 bytes (64.2% of budget), debug and release `sal`
/// alike. A trivial one-line export builds to 173 bytes, so nearly all of it is code. A
/// first fixture that also histogrammed the window measured 1918 bytes (93.7%), so it was
/// trimmed to keep headroom for codegen drift.
#[test]
fn wasm_kernel_under_2kb() {
    let tmp = common::TempDir::new("wasm");
    let out = tmp.0.join("kernel.wasm");
    let kernel = kernel_path();
    let stdout = sal(&tmp.0, &["build", "--target", "wasm", "--entry", "kernel", path_str(&kernel), "-o", path_str(&out)]);
    let bytes = fs::read(&out).expect("read kernel.wasm");
    let size = u64::try_from(bytes.len()).expect("size fits u64");
    println!("[budget] wasm_kernel_under_2kb: kernel.wasm = {size} bytes (budget < {WASM_BUDGET_BYTES})\n{stdout}");
    assert!(bytes.starts_with(b"\0asm\x01\0\0\0"), "not a WebAssembly 1.0 module");
    assert!(size > 0, "empty .wasm");
    assert!(size < WASM_BUDGET_BYTES, "kernel.wasm is {size} bytes, budget {WASM_BUDGET_BYTES}");
}

fn path_str(p: &Path) -> &str {
    p.to_str().expect("UTF-8 path")
}

/// Cross targets and the backend name `clang -print-targets` lists for each.
const MCU_TARGETS: &[(&str, &str)] = &[("thumbv7em-none-eabi", "thumb"), ("riscv32-unknown-elf", "riscv32")];

// @sace-calls assert_text_budget
/// Compile the `-Oz` IR for one cross target, or print why the target is skipped.
fn cross_text(clang: &Path, registered: &str, ir: &Path, triple: &str, backend: &str) -> Option<u64> {
    if !registered.lines().any(|line| line.split_whitespace().next() == Some(backend)) {
        println!("[budget] mcu_text_under_1_5kb {triple}: SKIP: `{}` has no `{backend}` backend registered", clang.display());
        return None;
    }
    let obj = ir.with_file_name(format!("kernel_{backend}.o"));
    let flags = ["-x", "ir", "-c", "-Oz", "-ffunction-sections", "-fdata-sections", "-Wno-override-module"];
    let out = Command::new(clang).arg(format!("--target={triple}")).args(flags).arg(ir).arg("-o").arg(&obj).output().expect("run clang");
    assert!(out.status.success(), "clang --target={triple} failed: {}", String::from_utf8_lossy(&out.stderr));
    Some(assert_text_budget(triple, &obj))
}

// @sace-calls cross_text
/// Baseline (2026-12-14, sandbox): `x86_64` `.text.kernel` = 197 bytes (12.8% of budget;
/// `mix` and `fir` inline into `kernel`). The bundled clang 23.1.1 (Lean toolchain) only
/// registers aarch64/arm64, wasm and x86 backends, so `thumbv7em-none-eabi` and
/// `riscv32-unknown-elf` print a SKIP line there; they are measured wherever clang has them.
#[test]
fn mcu_text_under_1_5kb() {
    let tmp = common::TempDir::new("mcu");
    let kernel = kernel_path();
    if cfg!(target_os = "linux") {
        let obj = tmp.0.join("kernel.o");
        let stdout = sal(&tmp.0, &["build", "--release", "--size", "--entry", "kernel", path_str(&kernel), "-o", path_str(&obj)]);
        println!("{stdout}");
        assert_text_budget(std::env::consts::ARCH, &obj);
    } else {
        println!("[budget] mcu_text_under_1_5kb host: SKIP: host objects are not ELF on {}", std::env::consts::OS);
    }
    let Some(clang) = find_clang() else {
        println!("[budget] mcu_text_under_1_5kb cross: SKIP: no clang found (set SAL_CLANG)");
        return;
    };
    let ir = tmp.0.join("kernel.ll");
    fs::write(&ir, sal(&tmp.0, &["emit", "llvm", "--size", "--entry", "kernel", path_str(&kernel)])).expect("write IR");
    let listing = Command::new(&clang).arg("-print-targets").output().expect("run clang -print-targets");
    let registered = String::from_utf8_lossy(&listing.stdout).into_owned();
    for (triple, backend) in MCU_TARGETS {
        cross_text(&clang, &registered, &ir, triple, backend);
    }
}

/// A deterministic module of `n` small functions in 5 shapes (arithmetic, call chain with a
/// branch, counted loop, fixed array, record). Shape-1 functions call their predecessor.
fn generate_module(n: usize) -> String {
    let mut src = String::from("record Pair\n  a: Int\n  b: Int\nend\n");
    for i in 0..n {
        let k = i % 97;
        let body = match i % 5 {
            0 => format!("  return (x & 1023) * {k} + {i}\n"),
            1 if i > 0 => format!("  if x > {k}\n    return f{}(x & 255)\n  end\n  return x - {k}\n", i - 1),
            1 => "  return x\n".to_string(),
            2 => format!("  var acc = 0\n  for j in 0..8\n    acc = acc + (x & 15) * j + {k}\n  end\n  return acc\n"),
            3 => format!("  let a = [x & 255, {k}, {i}, 7]\n  return arrayGet(a, 0) + arrayGet(a, 1) * arrayGet(a, 3)\n"),
            _ => format!("  let p = Pair(a: x & 4095, b: {k})\n  return p.a + p.b\n"),
        };
        let _ = write!(src, "function f{i}(x: Int) returns Int\n{body}end\n");
    }
    src
}

/// One full front-to-IR run; returns its wall time and the number of IR `define`s.
fn compile_once(src: &str) -> (Duration, usize) {
    let start = Instant::now();
    let module = parse_module(src).expect("generated module parses");
    check_module_native(&module).expect("generated module checks");
    let mir = lower_module_to_mir(&module, None).expect("generated module lowers to SAL-MIR");
    let ir = emit_mir_llvm_ir(&mir, LlvmOptLevel::O3).expect("generated module emits LLVM IR");
    let elapsed = start.elapsed();
    (elapsed, ir.lines().filter(|l| l.starts_with("define ")).count())
}

// @sace-calls generate_module
// @sace-calls compile_once
/// Times parse + check + `lower_module_to_mir` + `emit_mir_llvm_ir` (no clang), median of 3.
///
/// The floor is 50 ms, not the 1 s floor sketched in the spec: an optimized run takes well
/// under 1 s, so a 1 s floor would fail healthy builds. The IR must also define every one of
/// the 10,000 functions, so an empty pipeline still cannot pass.
///
/// Baseline (2026-12-14, sandbox, `x86_64` Ubuntu, 1,027,011 source bytes):
/// - `cargo test --release`: median 828 ms (8.3% of budget); the whole test binary ran in
///   2.56 s, and `cargo test --release -p sal-cli --test ci_budgets` took 46.0 s wall from a
///   cold target dir (43.4 s of it compiling).
/// - `cargo test` (debug): median 2.49 s (24.9% of budget); the test binary ran in 7.65 s.
#[test]
fn release_compile_10k_symbols() {
    let src = generate_module(COMPILE_SYMBOLS);
    let mut runs: Vec<Duration> = Vec::new();
    for _ in 0..3 {
        let (elapsed, defines) = compile_once(&src);
        assert!(defines >= COMPILE_SYMBOLS, "IR defines {defines} functions, expected {COMPILE_SYMBOLS}");
        runs.push(elapsed);
    }
    runs.sort();
    let median = runs[1];
    let profile = if cfg!(debug_assertions) { "debug" } else { "release" };
    println!("[budget] release_compile_10k_symbols ({profile}): median {median:?} of {runs:?}, {} source bytes (budget < {COMPILE_BUDGET:?})", src.len());
    assert!(median > COMPILE_FLOOR, "median {median:?} below the {COMPILE_FLOOR:?} floor: the pipeline did no work");
    assert!(median < COMPILE_BUDGET, "median {median:?} over the {profile} budget {COMPILE_BUDGET:?}");
}

/// Writes a logging shim for every prover into `dir/bin` and returns the environment that
/// resolves each one (by `$SAL_Z3` / `$SAL_BITWUZLA` / `$SAL_LEAN`, `PATH` or `~/.elan`) to it.
/// Every launch appends the shim's name to `dir/launches.log`.
#[cfg(unix)]
fn prover_trap(dir: &Path) -> Vec<(&'static str, PathBuf)> {
    let bin = dir.join("bin");
    fs::create_dir_all(&bin).expect("create shim dir");
    let log = dir.join("launches.log");
    for name in PROVER_SHIMS {
        let shim = bin.join(name);
        fs::write(&shim, format!("#!/bin/sh\necho {name} >> '{}'\nexit 1\n", log.display())).expect("write shim");
        fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).expect("chmod shim");
    }
    let key = dir.join("cache.key");
    vec![("PATH", bin.clone()), ("HOME", dir.to_path_buf()), ("SAL_CACHE_KEY_FILE", key), ("SAL_Z3", bin.join("z3")), ("SAL_BITWUZLA", bin.join("bitwuzla")), ("SAL_LEAN", bin.join("lean"))]
}

/// Run `sal <args>` in `dir` under `env`; returns its wall time, success and stdout + stderr.
fn sal_timed(dir: &Path, env: &[(&str, PathBuf)], args: &[&str]) -> (Duration, bool, String) {
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).envs(env.iter().map(|(k, v)| (*k, v))).output().expect("run sal");
    let elapsed = start.elapsed();
    (elapsed, out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

// @sace-calls prover_trap
// @sace-calls sal_timed
// @sace-calls generate_module
/// Fast-path firewall: `sal check` and a plain `sal build --target wasm` (no `--proofs`) launch
/// no solver or Lean binary, print no proof or elision report, and each stay under
/// [`FAST_PATH_BUDGET`]. A `sal prove --solver z3` control then must hit the `z3` shim, so the
/// trap is live and an empty launch log means something.
///
/// Baseline (2026-12-17, sandbox, debug `sal`): `check` 2.7 ms (kernel) / 26.7 ms (1k
/// functions); plain `wasm` 4.1 ms (kernel) / 113 ms (1k functions).
#[cfg(unix)]
#[test]
fn fast_path_launches_no_prover() {
    let tmp = common::TempDir::new("firewall");
    let env = prover_trap(&tmp.0);
    let big = tmp.0.join("big.sal");
    fs::write(&big, generate_module(FAST_PATH_SYMBOLS)).expect("write module");
    let (kernel, wasm) = (kernel_path(), tmp.0.join("big.wasm"));
    let runs: [(&str, Vec<&str>); 4] = [
        ("check kernel", vec!["check", path_str(&kernel)]),
        ("check 1k", vec!["check", path_str(&big)]),
        ("wasm kernel", vec!["build", "--target", "wasm", "--entry", "kernel", path_str(&kernel), "-o", "kernel.wasm"]),
        ("wasm 1k", vec!["build", "--target", "wasm", path_str(&big), "-o", path_str(&wasm)]),
    ];
    let profile = if cfg!(debug_assertions) { "debug" } else { "release" };
    for (label, args) in &runs {
        let (elapsed, ok, text) = sal_timed(&tmp.0, &env, args);
        println!("[budget] fast_path {label} ({profile}): {elapsed:?} (budget < {FAST_PATH_BUDGET:?})");
        assert!(ok, "{label} failed:\n{text}");
        assert!(!text.contains("obligations") && !text.contains("elided"), "{label} ran proof machinery:\n{text}");
        assert!(elapsed < FAST_PATH_BUDGET, "{label}: {elapsed:?} over the {profile} budget {FAST_PATH_BUDGET:?}");
    }
    let built = fs::metadata(&wasm).expect("big.wasm written").len();
    assert!(built > 16 * 1024, "big.wasm is {built} bytes: the 1k-function build did no work");
    let log = tmp.0.join("launches.log");
    assert!(!log.exists(), "the fast path launched a prover: {}", fs::read_to_string(&log).unwrap_or_default());
    let (_, _, text) = sal_timed(&tmp.0, &env, &["prove", "--solver", "z3", "--no-cache", path_str(&kernel)]);
    let launched = fs::read_to_string(&log).unwrap_or_default();
    assert!(launched.contains("z3"), "control: `sal prove --solver z3` did not reach the z3 shim:\n{text}");
}

mod common;

#[path = "ci_budgets/proofs_total.rs"]
mod proofs_total;

#[path = "ci_budgets/proofs_wasm.rs"]
mod proofs_wasm;

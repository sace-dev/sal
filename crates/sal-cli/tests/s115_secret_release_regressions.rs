//! Neon Sign-Off Audit 1 regressions of the native release pass on secret aggregates.
//!
//! * P0-2: matching (or releasing) a `Result<Vault, Int>` binds the 40-byte `Vault` payload
//!   (`tag: Bytes`, 32 plaintext `seed` bytes) into a release `match` binding `$rb.N`, a fresh
//!   stack slot on LLVM and Cranelift. It is now scrubbed by its own `Drop`: every `[40 x i8]`
//!   `alloca` of `useVault` gets a volatile `memset` and an `asm sideeffect` barrier, and a C
//!   dead-stack scan finds no seed byte after LLVM `-O3` / Cranelift AOT calls.
//! * P1-1: `let mut r = mk(); r = mk()` (and a 1,000-iteration overwrite loop, `break` /
//!   `continue` out of an overwriting loop, an early `return` after an overwrite, and an aliased
//!   `match r`) over `Result<Vault, Int>` and `Result<KeyPair, Int>` (`Secret<Bytes>`) verifies
//!   natively, leaks no allocation and traps nowhere under `sal run` (JIT), `sal test`, the
//!   in-process JIT, Cranelift AOT and LLVM `-O3`.
//!
//! Each `lk*` wrapper returns `1000 * (allocations leaked by the call) + result`.

use sal_codegen::aot::link_c_harness;
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object};
use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// The seed byte of every probe (`x = 167`, so a `Vault` seed is 32 x `0xA7`).
const KEY: i64 = 167;

const TYPES: &str = "extern function sal_rt_live_allocations() returns Int effects [ffi]
record Vault
  tag: Bytes
  seed: Secret<Array<UInt8, 32>>
end
record KeyPair
  publicKey: Bytes
  secretKey: Secret<Bytes>
end
function mkVault(x: Int) returns Result<Vault, Int> effects [alloc]
  let mut t = bytesNew()
  bytesPush(t, 1)
  return Ok(Vault(tag: t, seed: secret([x as UInt8; 32])))
end
function mkPair(x: Int) returns Result<KeyPair, Int> effects [alloc]
  let mut a = bytesNew()
  bytesPush(a, 1)
  let mut b = bytesNew()
  bytesPush(b, 167)
  return Ok(KeyPair(publicKey: a, secretKey: secret(b)))
end
";

/// Shapes over constructor `MK` (`mkVault` / `mkPair`) named `..SFX` (`Vault` / `Pair`), all
/// `(x, n) -> Int`. The first value of `r` holds the probed key `x`; an overwrite stores key
/// `x + 1`, so no LLVM register spill of a key splat shared by two inlined constructors (not
/// a stack slot) is mistaken for an unscrubbed copy.
const SHAPES: &str = "function useSFX(x: Int, n: Int) returns Int effects [alloc]
  match MK(x)
    case Ok(v)
      return n + 1
    case Err(e)
      return e
  end
end
function reassignSFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  r = MK(x + 1)
  return 1
end
function loopSFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < n
    r = MK(x + 1)
    i = i + 1
  end
  return i
end
function breakSFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < 2
    r = MK(x + 1)
    break
  end
  return 2
end
function continueSFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  let mut i = 0
  while i < 3
    i = i + 1
    r = MK(x + 1)
    continue
  end
  return i
end
function earlySFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  if n > 0
    r = MK(x + 1)
    return 4
  end
  return 5
end
function aliasSFX(x: Int, n: Int) returns Int effects [alloc]
  let mut r = MK(x)
  r = MK(x + 1)
  return match r
    case Ok(v)
      6
    case Err(e)
      e
  end
end
";

/// `(shape, n, result)` of every probe, per constructor.
const CASES: [(&str, i64, i64); 8] =
    [("use", 5, 6), ("reassign", 0, 1), ("loop", 1000, 1000), ("break", 0, 2), ("continue", 0, 3), ("early", 1, 4), ("early", 0, 5), ("alias", 0, 6)];

/// `(wrapper, n, want)` of every probe: `want` is the result with no leaked allocation.
fn cases() -> Vec<(String, i64, i64)> {
    let mut out = Vec::new();
    for suffix in ["Vault", "Pair"] {
        out.extend(CASES.iter().map(|(shape, n, r)| (format!("lk{shape}{suffix}"), *n, *r)));
    }
    out
}

// @sace-calls cases
/// The whole program: types, both shape sets, an `lk*` leak wrapper per shape and a `sal test`.
fn source() -> String {
    let mut src = TYPES.to_string();
    for (mk, suffix) in [("mkVault", "Vault"), ("mkPair", "Pair")] {
        src.push_str(&SHAPES.replace("MK(", &format!("{mk}(")).replace("SFX", suffix));
        for shape in ["use", "reassign", "loop", "break", "continue", "early", "alias"] {
            let _ = write!(
                src,
                "function lk{shape}{suffix}(x: Int, n: Int) returns Int effects [alloc, ffi]\n  let before = sal_rt_live_allocations()\n  \
                 let r = {shape}{suffix}(x, n)\n  return (sal_rt_live_allocations() - before) * 1000 + r\nend\n"
            );
        }
    }
    src.push_str("test \"secret release regressions\" effects [alloc]\n");
    for (name, n, want) in cases() {
        let _ = writeln!(src, "  assertEq({}({KEY}, {n}), {want})", name.trim_start_matches("lk"));
    }
    src.push_str("end\n");
    src
}

fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    module
}

/// A fresh scratch directory for `tag`.
fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_s115_secret_release_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap_or_else(|e| panic!("create {}: {e}", dir.display()));
    dir
}

fn sal(args: &[&str], cwd: &Path) -> (Output, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(args).current_dir(cwd).output().unwrap_or_else(|e| panic!("spawn sal: {e}"));
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    (out, text)
}

/// A C `main` running each probe from a zeroed stack and printing `name result stack_run`:
/// the longest run of `KEY` bytes the call left in the stack it released.
fn harness(cases: &[(String, i64, i64)]) -> String {
    let mut c = String::from("#include <stdint.h>\n#include <stdio.h>\n");
    for (name, ..) in cases {
        let _ = writeln!(c, "extern int64_t {name}(int64_t, int64_t);");
    }
    c.push_str("__attribute__((noinline)) static void prefault(void) {\n  volatile unsigned char big[65536];\n  for (int i = 0; i < 65536; i++) big[i] = 0;\n}\n");
    let _ = write!(c, "static int run_of(const volatile unsigned char *p, long n) {{\n  int run = 0, best = 0;\n  for (long i = 0; i < n; i++) {{\n    if (p[i] == {KEY}) {{ run++; if (run > best) best = run; }} else run = 0;\n  }}\n  return best;\n}}\n");
    c.push_str("__attribute__((noinline)) static int scan(void) {\n  volatile unsigned char here = 0;\n  return run_of(&here - 49152, 49152);\n}\n");
    for (i, (name, n, _)) in cases.iter().enumerate() {
        let _ = writeln!(c, "__attribute__((noinline)) static int64_t call_{i}(void) {{\n  volatile unsigned char pad[4096];\n  pad[0] = 0;\n  return {name}({KEY}, {n});\n}}");
    }
    c.push_str("int main(void) {\n  setvbuf(stdout, NULL, _IONBF, 0);\n");
    for (i, (name, n, _)) in cases.iter().enumerate() {
        let _ = writeln!(c, "  {{ prefault(); long long r = (long long)call_{i}(); int s = scan(); printf(\"{name}/{n} %lld %d\\n\", r, s); }}");
    }
    c.push_str("  return 0;\n}\n");
    c
}

// @sace-calls harness
/// Links `object` with [`harness`], runs it and checks every row: the leak-free result and
/// (for `Vault` probes) no seed byte left in the dead stack.
fn run_native(label: &str, dir: &Path, object: &[u8], cases: &[(String, i64, i64)]) {
    let (obj, exe) = (dir.join(format!("{label}.o")), dir.join(label));
    std::fs::write(&obj, object).unwrap_or_else(|e| panic!("{label}: write object: {e}"));
    link_c_harness(&obj, &harness(cases), &exe).unwrap_or_else(|e| panic!("{label}: link: {e}"));
    let out = Command::new(&exe).output().unwrap_or_else(|e| panic!("{label}: run: {e}"));
    let text = String::from_utf8_lossy(&out.stdout).into_owned();
    eprintln!("{label}:\n{text}");
    assert!(out.status.success(), "{label}: trapped ({:?}) after:\n{text}", out.status);
    for (name, n, want) in cases {
        let row = text.lines().find(|l| l.starts_with(&format!("{name}/{n} "))).unwrap_or_else(|| panic!("{label}: no row for {name}/{n}:\n{text}"));
        let cols: Vec<i64> = row.split_whitespace().skip(1).filter_map(|v| v.parse().ok()).collect();
        assert_eq!(cols.first(), Some(want), "{label}: {name}({KEY}, {n}) (1000 x leaked allocations + result)");
        assert!(cols.get(1).is_some_and(|run| *run < 4), "{label}: {name}({KEY}, {n}) left {:?} seed bytes in the dead stack", cols.get(1));
    }
}

// @sace-calls source
// @sace-calls checked
// @sace-calls cases
// @sace-calls run_native
// @sace-calls scratch
/// JIT (in process), Cranelift AOT and LLVM `-O3` (with clang): every probe returns its
/// leak-free result, nothing traps, and no seed byte survives in the released stack.
#[test]
fn secret_overwrites_and_payload_copies_release_and_scrub_on_every_native_backend() {
    let module = checked(&source());
    let jit = compile_module_native(&module).unwrap_or_else(|e| panic!("JIT: {e}"));
    for (name, n, want) in cases() {
        assert_eq!(jit.call_i64(&name, &[KEY, n]).unwrap_or_else(|e| panic!("JIT {name}: {e}")), want, "JIT {name}({KEY}, {n})");
    }
    let dir = scratch("native");
    let aot = compile_module_object(&module).unwrap_or_else(|e| panic!("AOT: {e}"));
    run_native("aot", &dir, &aot.object_bytes, &cases());
    if find_clang().is_some() {
        let opts = LlvmBuildOptions { opt: LlvmOptLevel::O3, ..LlvmBuildOptions::default() };
        let llvm = compile_module_llvm_object(&module, &opts).unwrap_or_else(|e| panic!("LLVM -O3: {e}"));
        run_native("llvm_o3", &dir, &llvm.object_bytes, &cases());
    } else {
        eprintln!("skipping LLVM -O3 (no clang)");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls source
// @sace-calls scratch
// @sace-calls sal
// @sace-calls cases
/// The CLI: `sal run` (JIT through the native pipeline) on every leak probe, and `sal test`.
#[test]
fn secret_release_probes_pass_sal_run_and_sal_test() {
    let dir = scratch("cli");
    std::fs::write(dir.join("rel.sal"), source()).unwrap_or_else(|e| panic!("write rel.sal: {e}"));
    for (name, n, want) in cases() {
        let (out, text) = sal(&["run", "rel.sal", &name, &KEY.to_string(), &n.to_string()], &dir);
        assert!(out.status.success() && text.contains(&format!("{name}([{KEY}, {n}]) = {want}")), "sal run {name} {n}:\n{text}");
    }
    let (out, text) = sal(&["test", "rel.sal"], &dir);
    assert!(out.status.success() && text.contains("PASS"), "sal test:\n{text}");
    let _ = std::fs::remove_dir_all(&dir);
}

/// Names of the values derived from `slot` in `body` by `getelementptr` (`slot` included).
fn derived(body: &str, slot: &str) -> Vec<String> {
    let mut out = vec![slot.to_string()];
    for line in body.lines().map(str::trim) {
        if let Some((lhs, rhs)) = line.split_once(" = getelementptr ")
            && rhs.contains(&format!("ptr {slot},"))
        {
            out.push(lhs.to_string());
        }
    }
    out
}

// @sace-calls source
// @sace-calls scratch
// @sace-calls sal
// @sace-calls ir_body
// @sace-calls derived
/// `sal emit llvm`: every 40-byte `Vault` stack slot of `useVault` (the user `match` binding
/// and the release pass's `$rb.N` payload copy) is volatile-zeroed and escaped by a barrier.
#[test]
fn every_vault_stack_slot_of_use_vault_is_volatile_zeroed() {
    let dir = scratch("ir");
    std::fs::write(dir.join("rel.sal"), source()).unwrap_or_else(|e| panic!("write rel.sal: {e}"));
    let (out, ir) = sal(&["emit", "llvm", "rel.sal"], &dir);
    assert!(out.status.success(), "sal emit llvm:\n{ir}");
    let body = common::extract_ir_fn(&ir, "useVault");
    let slots: Vec<&str> = body.lines().filter_map(|l| l.trim().split_once(" = alloca [40 x i8]").map(|(name, _)| name)).collect();
    assert!(slots.len() >= 2, "the `v` binding and the `$rb` payload copy each get a `Vault` slot:\n{body}");
    for slot in &slots {
        let names = derived(&body, slot);
        let zeroed = body.lines().any(|l| l.contains("@\"llvm.memset.p0.i64\"(") && l.contains("i1 true") && names.iter().any(|n| l.contains(&format!(" {n},"))));
        let barrier = body.lines().any(|l| l.contains("asm sideeffect \"\", \"r,~{memory}\"") && l.contains(&format!("(ptr {slot})")));
        assert!(zeroed && barrier, "`Vault` slot {slot} of useVault: volatile memset {zeroed}, barrier {barrier}:\n{body}");
    }
    eprintln!("useVault: {} `[40 x i8]` slots, all scrubbed", slots.len());
    let _ = std::fs::remove_dir_all(&dir);
}

mod common;

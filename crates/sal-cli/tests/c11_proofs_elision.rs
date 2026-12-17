//! End-to-end tests for `sal emit c --proofs <facts>` (Wave 1C):
//! - certified contract and body checks leave the C11 source (no `sal_*` checked helper, no
//!   `abort()` guard at a certified site), the result compiles under
//!   `cc -std=c11 -Wall -Wextra -Werror` and runs bit-identically to plain C11;
//! - a module whose functions are all proved total carries no trap stub or `<stdlib.h>`;
//! - tampered MACs, stale FIR hashes and unproved sibling sites fail closed (keep their guards
//!   and still abort);
//! - a `target(c)` override verifies against its own C11-resolved FIR hash.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_c11_proofs_{tag}_{}_{n}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn sal_cmd(key_file: &Path) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
    cmd.env("SAL_CACHE_KEY_FILE", key_file);
    cmd
}

fn ok(out: Output, what: &str) -> Output {
    assert!(
        out.status.success(),
        "{what} failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    out
}

fn prove_facts(key_file: &Path, sal_path: &Path, facts_path: &Path) {
    let out = sal_cmd(key_file).args(["prove", "--solver", "rust", "--no-cache", "--emit-facts"]).arg(facts_path).arg(sal_path).output();
    ok(out.expect("run sal prove"), "sal prove");
}

/// `(stdout C source, stderr report)` of `sal emit c [--proofs facts]`.
fn emit_c(key_file: &Path, sal_path: &Path, proofs: Option<&Path>, extra: &[&str]) -> (String, String) {
    let mut cmd = sal_cmd(key_file);
    cmd.args(["emit", "c"]).args(extra);
    if let Some(p) = proofs {
        cmd.arg("--proofs").arg(p);
    }
    let out = ok(cmd.arg(sal_path).output().expect("run sal emit c"), "sal emit c");
    (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
}

/// The first working C compiler, if any.
fn c_compiler() -> Option<&'static str> {
    ["cc", "clang", "gcc"].into_iter().find(|c| Command::new(c).arg("--version").output().is_ok_and(|o| o.status.success()))
}

/// Builds `code` + `harness` with `-std=c11 -Wall -Wextra -Werror -O2`.
fn compile(cc: &str, dir: &Path, tag: &str, code: &str, harness: &str) -> PathBuf {
    let (src, main, exe) = (dir.join(format!("{tag}.c")), dir.join(format!("{tag}_main.c")), dir.join(tag));
    fs::write(&src, code).expect("write C");
    fs::write(&main, harness).expect("write harness");
    let out = Command::new(cc).args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"]).arg(&src).arg(&main).arg("-o").arg(&exe).output();
    ok(out.expect("run cc"), &format!("cc {tag}"));
    exe
}

/// `true` when a function body (not a helper definition) of `code` mentions `needle`.
fn calls(code: &str, needle: &str) -> bool {
    code.lines().any(|l| !l.starts_with("static inline") && l.contains(needle))
}

fn run(exe: &Path, args: &[&str]) -> Output {
    Command::new(exe).args(args).output().expect("run compiled C")
}

const PROVED_MODULE: &str = r"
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
";

const HARNESS: &str = r#"#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int32_t runEntry(int32_t x);
int32_t unprovedAdd(int32_t a, int32_t b);
int main(int argc, char **argv) {
    if (argc > 2) { printf("%d\n", (int)unprovedAdd((int32_t)atol(argv[1]), (int32_t)atol(argv[2]))); return 0; }
    if (argc > 1) { printf("%d\n", (int)runEntry((int32_t)atol(argv[1]))); return 0; }
    for (int32_t x = 0; x <= 500; x++) { printf("%d\n", (int)runEntry(x)); }
    return 0;
}
"#;

#[test]
fn c11_proofs_drop_certified_guards_and_keep_parity() {
    let dir = scratch_dir("parity");
    let (key, sal, facts) = (dir.join("cache.key"), dir.join("proved.sal"), dir.join("proved.facts"));
    fs::write(&sal, PROVED_MODULE).expect("write sal");
    prove_facts(&key, &sal, &facts);
    let (plain, _) = emit_c(&key, &sal, None, &[]);
    let (proved, report) = emit_c(&key, &sal, Some(&facts), &[]);
    eprintln!("{report}");
    assert!(report.contains("helperStep:") && report.contains("boundedDouble:"), "expected certified body checks:\n{report}");
    let guards = ["sal_mul_i32(", "sal_div_i32(", "sal_rem_i32(", "sal_cast_i32_i16(", "sal_idx_", "sal_shl_i32_i32("];
    for helper in guards {
        assert!(calls(&plain, helper), "plain C11 must call `{helper}`:\n{plain}");
        assert!(!calls(&proved, helper), "certified `{helper}` guard must be gone:\n{proved}");
    }
    // Cast and index helpers are registered per use: certified ones are not even defined.
    assert!(!proved.contains("sal_cast_i32_i16") && !proved.contains("sal_idx_"), "{proved}");
    assert!(proved.contains("sal_shl_i32_i32_proved(") && !proved.contains("_proved(int32_t a, int32_t n) { if"), "{proved}");
    // Unproved sites keep their guards: `-shifted` next to proved sites, the unproved sibling's
    // add, and the exported `requires` (each still aborts).
    assert!(proved.contains("sal_neg_i32(shifted)") && proved.contains("sal_add_i32(a, b)"), "{proved}");
    let aborts = |c: &str| c.matches("abort();").count();
    assert!(aborts(&proved) < aborts(&plain), "plain {} vs proved {} abort sites", aborts(&plain), aborts(&proved));
    eprintln!("c11 proofs source: plain={} B, proved={} B", plain.len(), proved.len());

    let Some(cc) = c_compiler() else {
        eprintln!("no C compiler: skipping C11 compile/parity");
        return;
    };
    let (plain_exe, proved_exe) = (compile(cc, &dir, "plain", &plain, HARNESS), compile(cc, &dir, "proved", &proved, HARNESS));
    let (a, b) = (ok(run(&plain_exe, &[]), "plain C"), ok(run(&proved_exe, &[]), "proved C"));
    assert_eq!(a.stdout, b.stdout, "proved C11 diverged from plain C11");
    eprintln!("c11 proofs parity: {cc}, {} runEntry results identical", a.stdout.split(|&c| c == b'\n').filter(|l| !l.is_empty()).count());
    // Exported `requires` and the unproved overflow still abort.
    assert!(!run(&proved_exe, &["501"]).status.success(), "exported requires must still trap");
    assert!(!run(&proved_exe, &["2147483647", "1"]).status.success(), "unproved overflow must still trap");
    assert_eq!(run(&proved_exe, &["40", "2"]).stdout, b"42\n");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c11_proofs_all_total_module_has_no_trap_stubs() {
    let dir = scratch_dir("total");
    let (key, sal, facts) = (dir.join("cache.key"), dir.join("total.sal"), dir.join("total.facts"));
    let src = r"
function mix(a: UInt8, b: UInt8) returns UInt32
do
  let x = a as UInt32
  let y = b as UInt32
  return x * y + x / 3
end

function scaled(a: UInt8) returns UInt16
do
  let w = a as UInt16
  return w * 4 + 3
end
";
    fs::write(&sal, src).expect("write sal");
    prove_facts(&key, &sal, &facts);
    let (plain, _) = emit_c(&key, &sal, None, &[]);
    let (proved, report) = emit_c(&key, &sal, Some(&facts), &[]);
    assert!(report.contains("all functions total"), "expected every function proved total:\n{report}");
    assert!(plain.contains("abort();") && plain.contains("#include <stdlib.h>"), "{plain}");
    for stub in ["abort", "<stdlib.h>", "sal_mul_", "sal_add_", "sal_div_"] {
        assert!(!proved.contains(stub), "all-total C11 must not carry `{stub}`:\n{proved}");
    }
    let Some(cc) = c_compiler() else { return };
    let harness = r#"#include <stdio.h>
#include <stdint.h>
uint32_t mix(uint8_t a, uint8_t b);
uint16_t scaled(uint8_t a);
int main(void) {
    uint64_t h = 0;
    for (int a = 0; a < 256; a++) { h = h * 31u + scaled((uint8_t)a); for (int b = 0; b < 256; b++) { h = h * 31u + mix((uint8_t)a, (uint8_t)b); } }
    printf("%llu\n", (unsigned long long)h);
    return 0;
}
"#;
    let (a, b) = (compile(cc, &dir, "plain", &plain, harness), compile(cc, &dir, "proved", &proved, harness));
    assert_eq!(ok(run(&a, &[]), "plain").stdout, ok(run(&b, &[]), "proved").stdout);
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c11_proofs_tampered_and_stale_facts_fail_closed() {
    let dir = scratch_dir("fail_closed");
    let (key, sal, facts, tampered) = (dir.join("cache.key"), dir.join("mod.sal"), dir.join("mod.facts"), dir.join("tampered.facts"));
    fs::write(&sal, PROVED_MODULE).expect("write sal");
    prove_facts(&key, &sal, &facts);
    let (plain, _) = emit_c(&key, &sal, None, &[]);

    // 1. A flipped MAC byte rejects the whole file: byte-identical to plain C11.
    let mut text = fs::read_to_string(&facts).expect("read facts");
    let last = text.pop().expect("non-empty facts");
    text.push(if last == '0' { '1' } else { '0' });
    fs::write(&tampered, text).expect("write tampered facts");
    let (out, report) = emit_c(&key, &sal, Some(&tampered), &["--elide=smt"]);
    assert!(report.contains("signature verification failed"), "{report}");
    assert_eq!(out, plain, "tampered facts must elide nothing");
    let (flag_plain, _) = emit_c(&key, &sal, None, &["--fault=flag"]);
    let (flag_out, _) = emit_c(&key, &sal, Some(&tampered), &["--fault=flag"]);
    assert_eq!(flag_out, flag_plain, "tampered facts must elide nothing under --fault=flag");

    // 2. Editing a body makes its (and its callers') facts stale: their guards stay.
    fs::write(&sal, PROVED_MODULE.replace("let prod = diff * 2", "let prod = diff * 3")).expect("write edited sal");
    let (edited_plain, _) = emit_c(&key, &sal, None, &[]);
    let (stale, report) = emit_c(&key, &sal, Some(&facts), &[]);
    assert!(!report.contains("helperStep:") && !report.contains("runEntry:"), "stale facts must elide nothing:\n{report}");
    assert!(report.contains("FIR hash mismatch"), "{report}");
    assert!(calls(&stale, "sal_mul_i32(") && calls(&stale, "sal_div_i32("), "stale helperStep keeps its guards:\n{stale}");
    let Some(cc) = c_compiler() else { return };
    let (a, b) = (compile(cc, &dir, "edited", &edited_plain, HARNESS), compile(cc, &dir, "stale", &stale, HARNESS));
    assert_eq!(ok(run(&a, &[]), "edited plain").stdout, ok(run(&b, &[]), "stale").stdout);
    assert!(!run(&b, &["2147483647", "1"]).status.success(), "unproved overflow must still trap");
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn c11_proofs_respect_target_c_override() {
    let dir = scratch_dir("override");
    let (key, sal, facts) = (dir.join("cache.key"), dir.join("override.sal"), dir.join("override.facts"));
    let src = r"
function pick(x: Int32) returns Int32
  requires x >= 0 and x <= 100
  ensures result >= 0 and result <= 200
default
  return x + 1
target(c)
  return x + 50
end
";
    fs::write(&sal, src).expect("write override sal");
    prove_facts(&key, &sal, &facts);
    let (plain, _) = emit_c(&key, &sal, None, &[]);
    let (proved, report) = emit_c(&key, &sal, Some(&facts), &[]);
    assert!(report.contains("pick: "), "expected the target(c) body check elided:\n{report}");
    assert!(plain.contains("sal_add_i32(x, "), "{plain}");
    assert!(!calls(&proved, "sal_add_i32("), "{proved}");
    let Some(cc) = c_compiler() else { return };
    let harness = "#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\nint32_t pick(int32_t x);\nint main(int argc, char **argv) { (void)argc; printf(\"%d\\n\", (int)pick((int32_t)atol(argv[1]))); return 0; }\n";
    let exe = compile(cc, &dir, "proved", &proved, harness);
    assert_eq!(ok(run(&exe, &["10"]), "pick(10)").stdout, b"60\n");
    assert!(!run(&exe, &["101"]).status.success(), "requires must still trap");
    let _ = fs::remove_dir_all(&dir);
}

// @sace-calls scratch_dir
// @sace-calls prove_facts
// @sace-calls sal_cmd
// @sace-calls ok
/// CLI smoke check: `sal emit js|wgsl --proofs` consume the same verified facts as C11, drop
/// certified checks from stdout, and fall back to the plain source on a tampered facts file.
#[test]
fn js_and_wgsl_emit_consume_verified_proofs() {
    let dir = scratch_dir("js_wgsl");
    let (key, sal, facts, tampered) = (dir.join("cache.key"), dir.join("mod.sal"), dir.join("mod.facts"), dir.join("tampered.facts"));
    let src = "function boundedDouble(x: Int32) returns Int32\n  requires x >= 0 and x <= 1000\n  ensures result >= 0 and result <= 2000\ndo\n  return x + x\nend\n";
    fs::write(&sal, src).expect("write sal");
    prove_facts(&key, &sal, &facts);
    let mut text = fs::read_to_string(&facts).expect("read facts");
    let last = text.pop().expect("non-empty facts");
    text.push(if last == '0' { '1' } else { '0' });
    fs::write(&tampered, text).expect("write tampered facts");
    let emit = |target: &str, proofs: Option<&Path>| {
        let mut cmd = sal_cmd(&key);
        cmd.args(["emit", target]);
        if let Some(p) = proofs {
            cmd.arg("--proofs").arg(p);
        }
        let out = ok(cmd.arg(&sal).output().expect("run sal emit"), &format!("sal emit {target}"));
        (String::from_utf8_lossy(&out.stdout).into_owned(), String::from_utf8_lossy(&out.stderr).into_owned())
    };
    for target in ["js", "wgsl"] {
        let (plain, _) = emit(target, None);
        let (proved, report) = emit(target, Some(&facts));
        assert!(!proved.trim().is_empty(), "{target}: empty --proofs output");
        assert_ne!(proved, plain, "{target}: certified facts must drop at least one check:\n{report}");
        let (forged, _) = emit(target, Some(&tampered));
        assert_eq!(forged, plain, "{target}: tampered facts must elide nothing");
    }
    let (_, wgsl_report) = emit("wgsl", Some(&facts));
    assert!(wgsl_report.contains("boundedDouble"), "WGSL reports what it elided:\n{wgsl_report}");
    let _ = fs::remove_dir_all(&dir);
}

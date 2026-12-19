//! End-to-end `--proofs <facts>` on the Cranelift backends (Wave 1E-JIT):
//! - `sal run --proofs` (JIT) and plain `sal build --proofs` (AOT, no `--release`) elide the
//!   checks `sal prove --emit-facts` certified, with exactly the plain results;
//! - exported `requires` and an unproved sibling still trap;
//! - a tampered facts MAC and a stale `FIR` hash fail closed (nothing / nothing stale elided).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

static SEQ: AtomicU64 = AtomicU64::new(0);

fn scratch_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_jit_proofs_{tag}_{}_{n}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");
    dir
}

fn sal(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(dir)
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .args(args)
        .output()
        .expect("run sal")
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn ok(dir: &Path, args: &[&str]) -> String {
    let out = sal(dir, args);
    assert!(out.status.success(), "sal {args:?} failed:\n{}", text(&out));
    text(&out)
}

/// The `f(args) = value` line of a `sal run` (which calls `Int` functions only).
fn result_line(out: &str) -> String {
    out.lines().find(|l| l.contains(") = ")).unwrap_or_default().to_string()
}

const MODULE: &str = r"
function helperStep(a: Int, b: Int, shift: Int) returns Int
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
  let widened = narrowed as Int
  let table: Array<Int, 4> = [10, 20, 30, 40]
  let idx = a & 3
  let elem = arrayGet(table, idx)
  return elem + widened + rem - neg
end

function boundedDouble(x: Int) returns Int
  requires x >= 0 and x <= 1000
  ensures result >= 0 and result <= 2000
do
  return x + x
end

function runEntry(x: Int) returns Int
  requires x >= 0 and x <= 500
do
  return helperStep(x, x + 1, 2) + helperStep(x + 10, x + 2, 3) + boundedDouble(x)
end

function unprovedAdd(a: Int, b: Int) returns Int
do
  return a + b
end
";

fn setup(tag: &str) -> PathBuf {
    let dir = scratch_dir(tag);
    fs::write(dir.join("m.sal"), MODULE).expect("write sal");
    ok(&dir, &["prove", "--solver", "rust", "--no-cache", "--emit-facts", "m.facts", "m.sal"]);
    let mut facts = fs::read_to_string(dir.join("m.facts")).expect("read facts");
    let last = facts.pop().expect("non-empty facts");
    facts.push(if last == '0' { '1' } else { '0' });
    fs::write(dir.join("bad.facts"), facts).expect("write tampered facts");
    dir
}

#[test]
fn sal_run_proofs_keeps_results_and_traps_and_fails_closed() {
    let dir = setup("run");
    for x in ["0", "7", "42", "250", "500"] {
        let plain = ok(&dir, &["run", "m.sal", "runEntry", x]);
        let proved = ok(&dir, &["run", "--proofs", "m.facts", "m.sal", "runEntry", x]);
        assert!(proved.contains("helperStep:") && proved.contains("boundedDouble:"), "expected elided body checks:\n{proved}");
        assert!(proved.contains(CALL_SITE_REQUIRES) && !proved.contains("runEntry requires"), "Tier 0 call-site requires:\n{proved}");
        assert_eq!(result_line(&plain), result_line(&proved), "x={x}");
        assert!(!result_line(&plain).is_empty(), "{plain}");
    }
    let smt = ok(&dir, &["run", "m.sal", "runEntry", "7", "--proofs=m.facts", "--elide=smt"]);
    assert_eq!(result_line(&smt), result_line(&ok(&dir, &["run", "m.sal", "runEntry", "7"])));
    // Exported `requires` and an unproved sibling still trap.
    let entry = sal(&dir, &["run", "--proofs", "m.facts", "m.sal", "runEntry", "501"]);
    assert!(!entry.status.success() && text(&entry).contains("trap"), "{}", text(&entry));
    let sibling = sal(&dir, &["run", "--proofs", "m.facts", "m.sal", "unprovedAdd", "9223372036854775807", "1"]);
    assert!(!sibling.status.success(), "{}", text(&sibling));
    // A tampered MAC elides nothing.
    let tampered = ok(&dir, &["run", "--proofs", "bad.facts", "m.sal", "runEntry", "7"]);
    assert!(tampered.contains("signature verification failed") && !tampered.contains("helperStep:"), "{tampered}");
    assert_eq!(result_line(&tampered), result_line(&ok(&dir, &["run", "m.sal", "runEntry", "7"])));
    // A stale FIR hash: the edited function keeps every check.
    fs::write(dir.join("m.sal"), MODULE.replace("let prod = diff * 2", "let prod = diff * 3")).expect("edit");
    let stale = ok(&dir, &["run", "--proofs", "m.facts", "m.sal", "runEntry", "7"]);
    assert!(stale.contains("FIR hash mismatch") && !stale.contains("helperStep:"), "{stale}");
    assert_eq!(result_line(&stale), result_line(&ok(&dir, &["run", "m.sal", "runEntry", "7"])));
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn plain_sal_build_proofs_shrinks_the_cranelift_object_and_fails_closed() {
    let dir = setup("build");
    let entries = ["--entry", "runEntry", "--entry", "unprovedAdd"];
    let build = |extra: &[&str], out: &str| {
        let mut args = vec!["build"];
        args.extend_from_slice(extra);
        args.extend_from_slice(&entries);
        args.extend_from_slice(&["m.sal", "-o", out]);
        let log = ok(&dir, &args);
        (log, fs::read(dir.join(out)).expect("read object"))
    };
    let (_, plain) = build(&[], "plain.o");
    let (log, proved) = build(&["--proofs", "m.facts"], "proved.o");
    eprintln!("Cranelift AOT object sizes: plain={} B, proved={} B", plain.len(), proved.len());
    assert!(log.contains("helperStep:") && log.contains("runEntry:"), "{log}");
    assert!(log.contains(CALL_SITE_REQUIRES) && !log.contains("runEntry requires"), "{log}");
    assert!(!log.contains("LLVM"), "a plain build stays on Cranelift:\n{log}");
    assert!(proved.len() < plain.len(), "certified checks must shrink the object");
    let (bad_log, tampered) = build(&["--proofs", "bad.facts", "--elide=smt"], "bad.o");
    assert!(bad_log.contains("signature verification failed"), "{bad_log}");
    assert_eq!(tampered, plain, "a tampered MAC elides nothing");
    let _ = fs::remove_dir_all(&dir);
}

/// The call-site `requires` of `runEntry` Tier 0 certifies from its own `requires` (`x <= 500`).
const CALL_SITE_REQUIRES: &str = "helperStep requires 0, helperStep requires 1, helperStep requires 2, boundedDouble requires 0";

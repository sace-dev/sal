//! A failed quantified step must invalidate even individually safe stores.

mod backend_parity;

use std::process::Command;
use std::time::{Duration, Instant};

const LOOP: &str = r"function entry(edit spine: Slice<Int>, n: Int) returns Int
  requires 0 <= n and n <= sliceLength(spine)
  var depth = 0
  for j in 0..n
    invariant depth == j and n <= sliceLength(spine)
    invariant forall k in 0..depth => 0 <= sliceGet(spine, k)
    sliceSet(edit spine, j, -1)
    depth = depth + 1
  end
  return depth
end
";

fn prove(label: &str, src: &str, flags: &[&str]) -> String {
    let dir = backend_parity::temp_dir(label);
    std::fs::write(dir.join("case.sal"), src).expect("source");
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
        .args(["prove", "--lean", "--solver", "rust", "--no-cache"]).args(flags).arg("case.sal").output().expect("prove");
    let elapsed = start.elapsed();
    let report = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    eprintln!("{label} {elapsed:?}\n{report}");
    let _ = std::fs::remove_dir_all(dir);
    assert!(out.status.success() && elapsed < Duration::from_secs(5), "{report}");
    report
}

#[test]
fn failed_steps() {
    if !backend_parity::lean_available() { return; }
    let at_len = LOOP.replace("j, -1", "sliceLength(spine), 0");
    for (label, src) in [("poison_neg", LOOP), ("poison_at_len", at_len.as_str())] {
        let report = prove(label, src, &[]);
        assert!(report.contains("0 per-site goal(s)"), "{report}");
        for kind in ["SliceBounds in body", "AddOverflow in body"] {
            assert!(report.lines().any(|l| l.starts_with("UNKNOWN") && l.contains(kind)), "{report}");
        }
        assert!(!report.lines().any(|l| l.starts_with("PROVED") && l.contains("in body")), "{report}");
    }
}

#[test]
fn deadline_discards_verdicts() {
    if !backend_parity::lean_available() { return; }
    let report = prove("deadline", &LOOP.replace("j, -1", "j, 0"), &["--timeout-ms", "1"]);
    assert!(report.contains("Lean timed out after 1 ms") && !report.contains("PROVED  kernel"), "{report}");
}

#[test]
fn valid_store() {
    if !backend_parity::lean_available() { return; }
    let report = prove("valid_store", &LOOP.replace("j, -1", "j, 0"), &[]);
    for kind in ["SliceBounds in body", "AddOverflow in body"] {
        assert!(report.lines().any(|l| l.starts_with("PROVED  kernel") && l.contains(kind)), "{report}");
    }
}

#[cfg(unix)]
#[test]
fn only_inductive_clauses_elide() {
    use std::os::unix::process::ExitStatusExt;
    if !backend_parity::lean_available() { return; }
    let clang = sal_codegen::llvm::find_clang().expect("clang");
    let source = r"
function settleStamps(x: Int) returns Int
  requires x >= 0
  return x
end
function entry(seed: Int, n: Int) returns Int
  var acc = seed
  var x = 0
  for i in 0..n
    invariant x >= 0
    let settled = settleStamps(x)
    acc = acc + 1
    x = i
  end
  return acc
end
";
    for (label, src, valid, abort) in [
        ("inductive", source.to_owned(), true, false),
        ("bad_base", source.replace("invariant x >= 0", "invariant x > 0"), false, true),
        ("bad_step", source.replace("invariant x >= 0", "invariant x == 0"), false, true),
        ("bad_rank", source.replace("for i in 0..n", "while x < n")
            .replace("invariant x >= 0", "invariant x >= 0\n    decreases 1")
            .replace("x = i", "x = x + 1"), false, true),
        ("user_assert", source.replace("x = i", "assert(false)\n    x = i"), true, true),
    ] {
        let dir = backend_parity::temp_dir(label);
        std::fs::write(dir.join("case.sal"), src).expect("source");
        std::fs::write(dir.join("check.c"), r"
#include <stdint.h>
extern int64_t entry(int64_t, int64_t);
int main(void) { return entry(1, 4) != 5; }
").expect("harness");
        let sal = |args: &[&str]| {
            let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
            let msg = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(out.status.success(), "{label} {msg}");
            msg
        };
        let report = sal(&["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "facts", "case.sal"]);
        let rows = || report.lines().filter(|l| l.contains("entry#"));
        for kind in ["Contract in body", "requires 0 of `settleStamps`"] {
            let prefix = if valid { "PROVED  kernel" } else { "UNKNOWN" };
            assert!(rows().any(|l| l.contains(kind) && l.starts_with(prefix)), "{label} {report}");
        }
        assert!(rows().any(|l| l.contains("AddOverflow") && l.starts_with("UNKNOWN")), "{report}");
        assert_eq!(rows().filter(|l| l.starts_with("PROVED")).count(), if valid { 2 } else { 0 }, "{report}");
        let ir = sal(&["emit", "llvm", "--proofs", "facts", "case.sal"]);
        let entry = ir.split_once("@\"entry\"(").expect("entry").1.split_once("\n}").expect("body").0;
        assert_eq!(entry.contains("@.sal.trap(i32 4)"), !valid, "{label} {entry}");
        assert_eq!(entry.contains("@.sal.trap(i32 6)"), label == "user_assert", "{label} {entry}");
        for mode in ["--release", "--size"] {
            let built = sal(&["build", mode, "--proofs", "facts", "--entry", "entry", "case.sal", "-o", "case.o"]);
            assert_eq!(built.contains("entry: 1 body check(s)"), valid, "{label} {built}");
            assert!(Command::new(&clang).current_dir(&dir).args(["check.c", "case.o", "-o", "check"]).status().expect("link").success());
            let status = Command::new(dir.join("check")).current_dir(&dir).status().expect("run");
            if abort { assert_eq!(status.signal(), Some(6), "{label} {mode}"); }
            else { assert!(status.success(), "{label} {mode}"); }
        }
        let _ = std::fs::remove_dir_all(dir);
    }
}

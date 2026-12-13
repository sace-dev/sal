//! Check LLVM's optimized loops without timing them. Foreign aborts at both
//! optimization levels are exercised by llvm_slice_entry.

#![cfg(unix)]

mod backend_parity;

use std::path::Path;
use std::process::Command;

const SOURCE: &str = r"
function settleStamps(prev: UInt128, change: Bool, now: UInt128) returns UInt128
  requires prev <= now
  ensures result <= now
  if change
    return now
  end
  return prev
end
function benchCheck(n: Int) returns UInt128
  var stamp: UInt128 = 0
  for i in 0..n
    invariant stamp <= (i as UInt128) + 2
    let now = (i as UInt128) + 2
    stamp = settleStamps(stamp, i % 3 == 0, now)
  end
  return stamp
end
function helper(s: Slice<Int>, edit dst: Slice<Int>) returns Unit
  for i in 0..sliceLength(dst)
    sliceSet(edit dst, i, sliceGet(s, i & 3))
  end
end
function outer(x: Int, edit dst: Slice<Int>) returns Unit
  let a = [x, 1, 2, 3]
  helper(asSlice(a), edit dst)
end
function ro_get(s: Slice<Int>, i: Int) returns Int
  return sliceGet(s, i)
end
function ro_sub00(s: Slice<Int>) returns Int
  return sliceLength(subSlice(s, 0, 0))
end
function guarded(n: Int, x: Int) returns Int
  var acc = 0
  for i in 0..n
    acc = acc + ((i ^ x) & 7)
  end
  return acc
end
";

fn run(dir: &Path, program: &Path, args: &[&str]) -> (String, String) {
    let output = Command::new(program).current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(args).output().expect("run tool");
    let stdout = String::from_utf8(output.stdout).expect("stdout");
    let stderr = String::from_utf8(output.stderr).expect("stderr");
    assert!(output.status.success(), "{args:?}\n{stdout}\n{stderr}");
    (stdout, stderr)
}

fn body<'a>(ir: &'a str, name: &str) -> &'a str {
    ir.split("define ").skip(1).find(|d| d.lines().next().is_some_and(|line| {
        line.contains(&format!("@{name}(")) || line.contains(&format!("@\"{name}\"("))
    })).and_then(|d| d.split_once("\n}")).expect("kernel definition").0
}

/// Follow the small-trip-count edge of the guard. LLVM can reorder, vectorize
/// and unroll the two loops, so textual order is not a fast-path boundary.
fn check_fast_loop(f: &str, guard_prefix: &str) {
    use std::collections::{BTreeMap, BTreeSet};

    let mut blocks = BTreeMap::new();
    let mut name = "";
    for line in f.lines() {
        if !line.starts_with(' ') && let Some((label, _)) = line.split_once(':') {
            name = label;
        } else {
            blocks.entry(name).or_insert_with(Vec::new).push(line);
        }
    }
    let entry = &blocks["entry"];
    let cmp = entry.iter().find(|l| l.contains("icmp ") && l.contains(guard_prefix))
        .expect("trip count guard");
    let fast = if cmp.contains("icmp sl") { 0 } else {
        assert!(cmp.contains("icmp sg"), "{cmp}");
        1
    };
    let successors = |label| blocks[label].iter().flat_map(|line| line.split("label %").skip(1))
        .map(|s| s.split([',', ' ']).next().expect("branch target")).collect::<Vec<_>>();
    let mut todo = vec![successors("entry")[fast]];
    let mut seen = BTreeSet::new();
    let mut adds = 0;
    while let Some(label) = todo.pop() {
        if !seen.insert(label) { continue; }
        for line in &blocks[label] {
            assert!(!line.contains("sadd.with.overflow.i64") && !line.contains("@abort("), "{line}");
            adds += usize::from(line.contains(" = add "));
        }
        todo.extend(successors(label));
    }
    assert!(adds > 0 && f.contains("sadd.with.overflow.i64"), "{f}");
}

fn check_views(ir: &str, opt: &str) {
    let limits = ["1152921504606846975", "576460752303423487"];
    for f in [body(ir, "helper"), body(ir, ".sal.body.outer")] {
        assert!(limits.iter().all(|k| !f.contains(k)), "{f}");
    }
    let outer = body(opt, "outer");
    assert!(outer.contains("store i64") && !outer.contains("@helper("), "{outer}");
    // Exactly one descriptor guard survives in the public entry, none in the inlined loop.
    for name in ["outer", "ro_get", "ro_sub00"] {
        let public = body(opt, name);
        assert_eq!(public.matches(limits[0]).count(), 1, "{public}");
        assert!(!public.contains(limits[1]) && public.contains("@abort("), "{public}");
        let private = body(ir, &format!(".sal.body.{name}"));
        assert!(!private.contains("icmp slt i64") && !private.contains("with.overflow"), "{private}");
        assert!(limits.iter().all(|k| !private.contains(k)), "{private}");
    }
}

#[test]
fn optimized_trap_counts() {
    if !backend_parity::lean_available() { return; }
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir("llvm-ir-gate");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    std::fs::write(dir.join("gate.sal"), SOURCE).expect("source");
    let (report, _) = run(&dir, sal, &["prove", "--entry", "benchCheck", "--entry", "ro_sub00", "--entry", "guarded", "--solver", "rust", "--lean", "--emit-facts", "facts", "gate.sal"]);
    let (ir, notes) = run(&dir, sal, &["emit", "llvm", "--entry", "benchCheck", "--entry", "outer", "--entry", "guarded", "--entry", "ro_get", "--entry", "ro_sub00", "--proofs", "facts", "gate.sal"]);
    std::fs::write(dir.join("gate.ll"), &ir).expect("IR");
    let (opt, _) = run(&dir, &clang, &["-O3", "-S", "-emit-llvm", "gate.ll", "-o", "-"]);
    std::fs::remove_dir_all(dir).expect("cleanup");
    assert!(report.lines().any(|l| l.starts_with("PROVED  kernel benchCheck") && l.contains("requires 0 of `settleStamps`")), "{report}");
    assert!(report.lines().any(|l| l.starts_with("PROVED  kernel benchCheck") && l.contains("Contract in body")), "{report}");
    assert!(notes.contains("settleStamps ensures 0"), "{notes}");
    check_views(&ir, &opt);
    let wide = body(&opt, "benchCheck");
    assert!(wide.contains("phi i128") && !wide.contains("@abort(") && !wide.contains("@settleStamps"), "{wide}");
    for f in [body(&ir, "benchCheck"), wide] {
        assert!(!f.contains("uadd.with.overflow.i128"), "{f}");
    }
    check_fast_loop(body(&opt, "guarded"), "131762457669353940");
}

const WINDOW: &str = r"
record Ring
  capacity: UInt64
  oldest: UInt64
  next: UInt64
end
record Push
  ring: Ring
  evicted: Bool
end
record Catchup
  missed: UInt64
  resume: UInt64
end
function ringValid(r: Ring) returns Bool
  return 0 < r.capacity and r.oldest <= r.next and r.next - r.oldest <= r.capacity
end
function ringNew(n: UInt64) returns Ring
  requires n > 0
  ensures ringValid(result) and result.capacity == n
  ensures result.oldest == 0 and result.next == 0
  return Ring(capacity: n, oldest: 0, next: 0)
end
function one(b: Bool) returns UInt64
  return if b
    1
  else
    0
  end
end
function boolCode(b: Bool) returns Int
  return if b
    1
  else
    0
  end
end
function ringFull(r: Ring) returns Bool
  requires r.oldest <= r.next
  return r.next - r.oldest == r.capacity
end
function ringPush(r: Ring, retired: UInt64) returns Push
  requires ringValid(r)
  requires r.next < 0xFFFFFFFFFFFFFFFF
  requires retired <= r.next + 1 - r.oldest - one(r.next - r.oldest == r.capacity)
  ensures ringValid(result.ring) and result.ring.capacity == r.capacity
  ensures result.ring.next == r.next + 1
  ensures result.evicted == ringFull(r)
  ensures result.ring.oldest == retired + r.oldest + one(result.evicted)
  let evicted = ringFull(r)
  let oldest = if evicted
    r.oldest + 1
  else
    r.oldest
  end
  let updated = Ring(capacity: r.capacity, oldest: oldest + retired, next: r.next + 1)
  return Push(ring: updated, evicted: evicted)
end
function unrelatedNonneg(xs: Slice<Int>, n: Int) returns Bool
  requires 0 <= n and n <= sliceLength(xs)
  ensures result == (forall k in 0..n => sliceGet(xs, k) >= 0)
  for i in 0..n
    invariant forall k in 0..i => sliceGet(xs, k) >= 0
    if sliceGet(xs, i) < 0
      return false
    end
  end
  return true
end
function ringSlot(r: Ring, seq: UInt64) returns UInt64
  requires ringValid(r)
  requires r.oldest <= seq and seq < r.next
  ensures result < r.capacity and result == seq % r.capacity
  return seq % r.capacity
end
function ringCatchup(r: Ring, cursor: UInt64) returns Catchup
  requires ringValid(r)
  requires cursor <= r.next
  ensures cursor >= r.oldest or (result.missed == r.oldest - cursor and result.resume == r.oldest)
  ensures cursor < r.oldest or (result.missed == 0 and result.resume == cursor)
  ensures r.oldest <= result.resume and result.resume <= r.next
  ensures r.next - result.resume <= r.capacity
  ensures result.missed + (r.next - result.resume) == r.next - cursor
  if cursor < r.oldest
    return Catchup(missed: r.oldest - cursor, resume: r.oldest)
  end
  return Catchup(missed: 0, resume: cursor)
end
function benchWindow(iterations: Int) returns Int
  var acc = 0
  var ring = ringNew(16)
  for i in 0..iterations
    invariant ringValid(ring) and ring.capacity == 16 and ring.next == (i as UInt64)
    let pushed = ringPush(ring, 0)
    ring = pushed.ring
    let lag = (i as UInt64) & 31
    let cursor: UInt64 = if lag > ring.next
      0
    else
      ring.next - lag
    end
    let catchup = ringCatchup(ring, cursor)
    acc = acc + ((ringSlot(ring, ring.next - 1) as Int) + (catchup.missed as Int) + boolCode(pushed.evicted))
  end
  return acc
end
";

#[test]
fn unsigned_window_preconditions() {
    check_window("window", WINDOW, None);
}

#[test]
fn unsigned_window_bad_capacity() {
    check_window("wrong_capacity", &WINDOW.replace("ring.capacity == 16", "ring.capacity == 17"), Some(2));
}

#[test]
fn unsigned_window_past_end() {
    check_window("past_end", &WINDOW.replace("ring.next - 1)", "ring.next)"), Some(11));
}

fn check_window(label: &str, source: &str, rejected: Option<usize>) {
    use std::os::unix::process::ExitStatusExt;
    if !backend_parity::lean_available() { return; }
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir(label);
    std::fs::write(dir.join("window.sal"), source).expect("source");
    std::fs::write(dir.join("check.c"), r"
#include <stdint.h>
extern int64_t benchWindow(int64_t);
int main(void) { return benchWindow(64) != 768; }
").expect("harness");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    let (report, _) = run(&dir, sal, &["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "120000", "--emit-facts", "facts", "window.sal"]);
    if let Some(site) = rejected {
        let prefix = format!("UNKNOWN        benchWindow#s{site} ");
        assert!(report.lines().any(|l| l.starts_with(&prefix)), "{label} {report}");
    } else {
        for site in 2..=14 {
            let prefix = format!("PROVED  kernel benchWindow#s{site} ");
            assert!(report.lines().any(|l| l.starts_with(&prefix)), "{report}");
        }
        let (raw, _) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "benchWindow", "window.sal"]);
        std::fs::write(dir.join("window.ll"), raw).expect("IR");
        let (opt, _) = run(&dir, &clang, &["-O3", "-S", "-emit-llvm", "window.ll", "-o", "-"]);
        let ir = body(&opt, "benchWindow");
        // Slot < 16, certified byte for missed, and one eviction bit.
        // LLVM may compare against either the inclusive bound or its successor.
        check_fast_loop(ir, "340345831618257");
        assert_eq!(ir.matches("call void @abort(").count(), 1, "{ir}");
        assert_eq!(ir.matches("call { i64, i1 } @llvm.sadd.with.overflow.i64").count(), 1, "{ir}");
    }
    for mode in ["--release", "--size"] {
        let (built, _) = run(&dir, sal, &["build", mode, "--proofs", "facts", "--entry", "benchWindow", "window.sal", "-o", "case.o"]);
        if rejected.is_none() {
            assert!(built.contains("benchWindow: 6 body check(s)"), "{built}");
            for (helper, count) in [("ringPush", 3), ("ringCatchup", 2), ("ringSlot", 2)] {
                for clause in 0..count {
                    assert!(built.contains(&format!("{helper} requires {clause}")), "{built}");
                }
            }
        }
        assert!(Command::new("cc").current_dir(&dir).args(["check.c", "case.o", "-o", "check"]).status().expect("link").success());
        let status = Command::new(dir.join("check")).current_dir(&dir).status().expect("run");
        if rejected.is_some() { assert_eq!(status.signal(), Some(6), "{label} {mode}"); }
        else { assert!(status.success(), "{label} {mode}"); }
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

const PTREE_SUMMARY: &str = r"
function stamp(present: Bool, value: UInt128) returns Option<UInt128>
  if present
    return Some(value)
  end
  return None
end
function stampMax(a: Option<UInt128>, b: Option<UInt128>) returns Option<UInt128>
  ensures isSome(b) or result == a
  ensures isSome(a) or result == b
  ensures isNone(a) or isNone(b) or result == Some(max(unwrapOr(a, 0), unwrapOr(b, 0)))
  if isSome(a) and unwrapOr(a, 0) >= unwrapOr(b, 0)
    return a
  end
  return b
end
function countSum(a: UInt64, b: UInt64) returns UInt64
  ensures a > 0xFFFFFFFFFFFFFFFF - b or result == a + b
  ensures a <= 0xFFFFFFFFFFFFFFFF - b or result == 0xFFFFFFFFFFFFFFFF
  if a > 0xFFFFFFFFFFFFFFFF - b
    return 0xFFFFFFFFFFFFFFFF
  end
  return a + b
end
function summaryStep(x: UInt64, y: UInt64) returns UInt64
  let a = stamp((x & 1) != 0, (((x >> 32) as UInt128) << 64) | (y as UInt128))
  let b = stamp((x & 2) != 0, (((y >> 32) as UInt128) << 64) | (x as UInt128))
  let newest = stampMax(a, b)
  let total = countSum(x, y)
  if isNone(newest)
    return total
  end
  let value = unwrapOr(newest, 0)
  return total ^ ((value >> 64) as UInt64) ^ rotateLeft((value & 0xFFFFFFFFFFFFFFFF) as UInt64, 11) ^ 1
end
function advance(state: UInt64) returns UInt64
  var x = state ^ (state << 13)
  x = x ^ (x >> 7)
  return x ^ (x << 17)
end
function benchSummary(iterations: Int, seed: UInt64) returns UInt64
  var digest: UInt64 = 0
  var y = seed
  for i in 0..iterations
    let x = advance(y)
    y = advance(x)
    digest = rotateLeft(digest, 7) ^ summaryStep(x, y)
  end
  return digest
end
";

#[test]
fn ptree_summary_branchless_wide_option() {
    if !backend_parity::lean_available() { return; }
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir("ptree-summary-gate");
    std::fs::write(dir.join("ptree.sal"), PTREE_SUMMARY).expect("source");
    let sal = Path::new(env!("CARGO_BIN_EXE_sal"));
    run(&dir, sal, &["prove", "--solver", "rust", "--lean", "--no-cache", "--timeout-ms", "120000", "--emit-facts", "facts", "ptree.sal"]);
    let (raw, _) = run(&dir, sal, &["emit", "llvm", "--proofs", "facts", "--entry", "benchSummary", "ptree.sal"]);
    std::fs::write(dir.join("ptree.ll"), raw).expect("IR");
    let (opt, _) = run(&dir, &clang, &["-O3", "-S", "-emit-llvm", "ptree.ll", "-o", "-"]);
    let ir = body(&opt, "benchSummary");
    assert!(!ir.contains("call void @abort(") && !ir.contains("memcpy"), "{ir}");
    assert!(ir.contains("select i1") && ir.contains("i128"), "{ir}");
    // Entry guard + loop backedge only: zero conditional branches inside the loop body.
    assert!(ir.matches("br i1").count() <= 2, "{ir}");
    std::fs::write(dir.join("check.c"), "#include <stdint.h>\nextern uint64_t benchSummary(int64_t, uint64_t);\nint main(void) { return benchSummary(64, 1ULL) != 12926310093505441123ULL; }\n").expect("harness");
    for mode in ["--release", "--size"] {
        run(&dir, sal, &["build", mode, "--proofs", "facts", "--entry", "benchSummary", "ptree.sal", "-o", "ptree.o"]);
        assert!(Command::new("cc").current_dir(&dir).args(["check.c", "ptree.o", "-o", "check"]).status().expect("link").success());
        assert!(Command::new(dir.join("check")).current_dir(&dir).status().expect("run").success(), "{mode}");
    }
    std::fs::remove_dir_all(dir).expect("cleanup");
}

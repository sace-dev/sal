//! Kernel proofs and checked release execution for FIR contracts.

#![cfg(unix)]

mod backend_parity;

use std::os::unix::process::ExitStatusExt;
use std::process::Command;
use backend_parity::temp_dir;
use sal_codegen::llvm::find_clang;

fn check(label: &str, source: &str, harness: &str, abort: bool, verify: impl Fn(&str, &str)) {
    if !backend_parity::lean_available() { return; }
    let clang = find_clang().expect("clang");
    let dir = temp_dir(label);
    std::fs::write(dir.join("case.sal"), source).expect("source");
    let sal = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
        let msg = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{msg}");
        msg
    };
    let report = sal(&["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "facts", "case.sal"]);
    let built = sal(&["build", "--release", "--proofs", "facts", "--entry", "entry", "case.sal", "-o", "case.o"]);
    verify(&report, &built);
    std::fs::write(dir.join("check.c"), harness).expect("harness");
    assert!(Command::new(clang).current_dir(&dir).args(["check.c", "case.o", "-o", "check"]).status().expect("link").success());
    let status = Command::new(dir.join("check")).current_dir(&dir).status().expect("run");
    if abort { assert_eq!(status.signal(), Some(6)); } else { assert!(status.success()); }
    let _ = std::fs::remove_dir_all(dir);
}

fn site(report: &str, owner: &str, kind: &str, proved: bool) {
    let prefix = if proved { "PROVED  kernel" } else { "UNKNOWN" };
    assert!(report.lines().any(|l| l.contains(owner) && l.contains(kind) && l.starts_with(prefix)), "{owner} {kind}\n{report}");
}

const EDIT: &str = r"
record Counter
  value: Int
end
function acquirePin(edit pins: Slice<Int>, edit count: Int)
  requires sliceLength(pins) > 0
  requires count < 100
  ensures count == old(count) + 1
  ensures sliceGet(pins, 0) == old(count)
  sliceSet(edit pins, 0, count)
  count = count + 1
end
function entry(edit pins: Slice<Int>, edit c: Counter)
  requires sliceLength(pins) > 0
  requires c.value < 100
  ensures c.value == old(c.value) + 1
  var n = c.value
  acquirePin(edit pins, edit n)
  c.value = n
end
";

const DRIVER: &str = r"
#include <stdint.h>
typedef struct { int64_t *base, len, list; } View;
extern void entry(View*, int64_t*);
int main(void) {
    int64_t x = 0, n = 3;
    View v = { &x, 1, 0 };
    entry(&v, &n);
    return x != 3 || n != 4;
}
";

#[test]
fn mixed_edits() {
    for (i, source) in [EDIT.to_owned(), EDIT.replace("== old(count) +", "!= old(count) +"),
        EDIT.replace("count = count + 1", "count = count + 2")].iter().enumerate() {
        check("mixed", source, DRIVER, i != 0, |report, built| {
            site(report, "acquirePin#", "ensures clause 0", i == 0);
            assert_eq!(built.contains("acquirePin ensures 0"), i == 0, "{built}");
            if i == 0 {
                site(report, "entry#", "ensures clause 0", true);
                assert!(built.contains("entry ensures 0"), "{built}");
            }
        });
    }
}

const BENCH: &str = r"
record Stamps
  exact: UInt128
  tolerant: UInt128
end
function ordered(s: Stamps, now: UInt128) returns Bool
  return s.exact <= s.tolerant and s.tolerant <= now
end
function settleStamps(s: Stamps, eq: Bool, tol: Bool, now: UInt128) returns Stamps
  requires ordered(s, now)
  ensures ordered(result, now)
  if eq and tol
    return Stamps(exact: now, tolerant: now)
  end
  return s
end
function entry(n: Int, seed: Int) returns Int
  var st = Stamps(exact: 0, tolerant: 0)
  var acc = seed
  for i in 0..n
    invariant ordered(st, (i as UInt128) + 2)
    let now = (i as UInt128) + 2
    st = settleStamps(st, i % 3 == 0, true, now)
    acc = acc + 1
  end
  return acc
end
";

const RUN: &str = r"
#include <stdint.h>
extern int64_t entry(int64_t, int64_t);
int main(void) { return entry(4, 0) != 4; }
";

#[test]
fn stamps() {
    check("stamps", BENCH, RUN, false, |report, built| {
        site(report, "entry#", "requires 0 of `settleStamps`", true);
        site(report, "entry#", "AddOverflow", false);
        assert!(built.contains("settleStamps requires 0"), "{built}");
    });
}

const WINDOW: &str = r"
record Ring
  next: UInt64
end
record Push
  ring: Ring
end
function ringValid(r: Ring) returns Bool
  return r.next > 0
end
function ringPush(r: Ring, value: UInt64) returns Push
  requires ringValid(r)
  ensures ringValid(result.ring)
  if r.next == 100
    return Push(ring: Ring(next: 1))
  end
  return Push(ring: r)
end
function ringCatchup(r: Ring, cursor: UInt64) returns UInt64
  requires ringValid(r)
  return r.next
end
function ringSlot(r: Ring, index: UInt64) returns Int
  requires ringValid(r)
  return 1
end
function entry(n: Int, seed: Int) returns Int
  var ring = Ring(next: 1)
  var cursor: UInt64 = 0
  var acc = seed
  for i in 0..n
    invariant ringValid(ring)
    let push = ringPush(ring, 0)
    ring = push.ring
    cursor = ringCatchup(ring, cursor)
    acc = acc + ringSlot(ring, ring.next - 1)
  end
  return acc
end
";

#[test]
fn window() {
    let guarded = WINDOW.replace("for i in 0..n", "var i = 0\n  while i < n")
        .replace("invariant ringValid(ring)", "invariant i >= 0 and ringValid(ring)\n    decreases n - i\n    i = i + 1");
    for (i, src) in [WINDOW.to_owned(), guarded, WINDOW.replace("invariant ringValid(ring)", "invariant ring.next > 1"),
        WINDOW.replace("invariant ringValid(ring)", "invariant i == 0 and ringValid(ring)")].iter().enumerate() {
        check("window", src, RUN, i >= 2, |report, built| {
            for name in ["ringPush", "ringCatchup", "ringSlot"] {
                site(report, "entry#", &format!("requires 0 of `{name}`"), i < 2);
                assert_eq!(built.contains(&format!("{name} requires 0")), i < 2, "{built}");
            }
            site(report, "entry#", "SubOverflow", i < 2);
            site(report, "entry#", "AddOverflow", false);
        });
    }
}

const ARENA: &str = r"
function entry(nodes: Slice<Int>, edges: Slice<Int>) returns Int
  requires forall j in 0..sliceLength(edges) => 0 <= sliceGet(edges, j) and sliceGet(edges, j) < sliceLength(nodes)
  var value = 0
  for i in 0..sliceLength(edges)
    value = sliceGet(nodes, sliceGet(edges, i))
  end
  return value
end
";

const LOOKUP: &str = r"
#include <stdint.h>
typedef struct { int64_t *base, len, list; } View;
extern int64_t entry(View*, View*);
int main(void) {
    int64_t n = 42, index = 0;
    View nodes = { &n, 1, 0 }, edges = { &index, 1, 0 };
    return entry(&nodes, &edges) != 42;
}
";

#[test]
fn arena() {
    let bad = LOOKUP.replace("index = 0", "index = 1");
    for (i, src) in [ARENA.to_owned(), ARENA.replace(" < sliceLength(nodes)", " <= sliceLength(nodes)")].iter().enumerate() {
        check("arena", src, if i == 0 { LOOKUP } else { &bad }, i != 0, |report, built| {
            let rows: Vec<_> = report.lines().filter(|l| l.contains("SliceBounds in body")).collect();
            assert_eq!(rows.len(), 2, "{report}");
            assert!(rows[0].starts_with("PROVED  kernel"), "{report}");
            assert!(rows[1].starts_with(if i == 0 { "PROVED  kernel" } else { "UNKNOWN" }), "{report}");
            assert!(built.contains(if i == 0 { "entry: 2 body check(s)" } else { "entry: 1 body check(s)" }), "{built}");
        });
    }
    check("invalid", ARENA, &bad, true, |_, _| {});
}

const CARTESIAN: &str = r"
function popYielding(spine: Slice<Int>, depth: Int, at: Int) returns Int
  requires 0 <= depth and depth <= at and at <= sliceLength(spine)
  requires forall k in 0..depth => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
  ensures 0 <= result and result <= at
  ensures forall k in 0..result => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
  var d = depth
  while d > 1
    invariant 0 <= d and d <= depth
    invariant forall k in 0..d => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
    decreases d
    d = d - 1
  end
  return d
end
function belowOf(spine: Slice<Int>, d: Int) returns Int
  requires 0 <= d and d <= sliceLength(spine)
  if d > 0
    return sliceGet(spine, d - 1)
  end
  return 0
end
function attach(edit spine: Slice<Int>, d: Int, at: Int) returns Int
  requires 0 <= d and d <= at and at < sliceLength(spine)
  requires forall k in 0..d => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
  ensures 0 <= result and result <= at + 1
  ensures sliceLength(spine) == old(sliceLength(spine))
  ensures forall k in 0..result => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at + 1
  sliceSet(edit spine, d, at)
  return d + 1
end
function shapeStep(edit spine: Slice<Int>, depth: Int, at: Int) returns Int
  requires 0 <= depth and depth <= at and at < sliceLength(spine)
  requires forall k in 0..depth => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
  ensures 0 <= result and result <= at + 1
  ensures sliceLength(spine) == old(sliceLength(spine))
  ensures forall k in 0..result => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at + 1
  let d = popYielding(spine, depth, at)
  let below = belowOf(spine, d)
  return attach(edit spine, d, at)
end
function entry(edit spine: Slice<Int>, n: Int) returns Int
  requires 0 <= n and n <= sliceLength(spine)
  var depth = 0
  for at in 0..n
    invariant 0 <= depth and depth <= at and n <= sliceLength(spine)
    invariant forall k in 0..depth => 0 <= sliceGet(spine, k) and sliceGet(spine, k) < at
    depth = shapeStep(edit spine, depth, at)
  end
  return depth
end
";

const SPINE: &str = r"
#include <stdint.h>
typedef struct { int64_t *base, len, list; } View;
extern int64_t entry(View*, int64_t);
int main(void) {
    int64_t nodes[4] = {0};
    View v = {nodes, 4, 0};
    return entry(&v, 4) != 2 || nodes[1] != 3;
}
";

#[test]
fn cartesian() {
    check("cartesian", CARTESIAN, SPINE, false, |report, built| {
        assert!(!report.contains("UNKNOWN"), "{report}");
        site(report, "popYielding#", "ensures clause 1", true);
        site(report, "attach#", "SliceBounds in body", true);
        site(report, "attach#", "ensures clause 2", true);
        site(report, "shapeStep#", "requires 1 of `attach`", true);
        site(report, "shapeStep#", "ensures clause 2", true);
        site(report, "entry#", "requires 1 of `shapeStep`", true);
        for clause in ["shapeStep ensures 2", "attach requires 1", "shapeStep requires 1"] {
            assert!(built.contains(clause), "{built}");
        }
    });
}

#[test]
fn corrupt_spine() {
    let bad = CARTESIAN.replace("sliceSet(edit spine, d, at)", "sliceSet(edit spine, d, -1)");
    check("corrupt", &bad, SPINE, true, |report, built| {
        site(report, "attach#", "ensures clause 2", false);
        site(report, "shapeStep#", "ensures clause 2", false);
        assert!(!built.contains("attach ensures 2"), "{built}");
    });
}

#[test]
fn composed_axioms() {
    if !backend_parity::lean_available() { return; }
    let dir = temp_dir("axioms");
    std::fs::write(dir.join("tree.sal"), CARTESIAN).expect("source");
    let output = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
        .args(["emit", "lean", "tree.sal"]).output().expect("emit");
    assert!(output.status.success());
    let mut source = String::from_utf8(output.stdout).expect("Lean source");
    let names: Vec<_> = source.lines().filter_map(|l| l.strip_prefix("theorem «$SalProof»."))
        .filter_map(|l| l.split_whitespace().next().map(str::to_owned)).collect();
    assert!(names.iter().any(|s| s == "entry.«$total»"));
    for name in &names {
        source.push_str(&format!("\n#print axioms Tree.«$SalProof».{name}\n"));
    }
    let helpers = ["guard_wp", "check_wp", "true_wp", "checked_true", "and_true"];
    for helper in helpers {
        source.push_str(&format!("\n#print axioms SalRt.{helper}\n"));
    }
    std::fs::write(dir.join("tree.lean"), source).expect("Lean file");
    let run = backend_parity::lean_command().current_dir(&dir).arg("tree.lean").output().expect("Lean");
    let report = String::from_utf8_lossy(&run.stdout);
    assert!(run.status.success(), "{report}");
    let audits: Vec<_> = report.lines().filter(|l| l.contains("axioms")).collect();
    assert_eq!(audits.len(), names.len() + helpers.len(), "{report}");
    for line in audits {
        if line.contains("does not depend on any axioms") { continue; }
        let (_, list) = line.split_once("axioms: [").expect("axiom list");
        assert!(list.trim_end_matches(']').split(", ").all(|a|
            ["propext", "Classical.choice", "Quot.sound"].contains(&a)), "{line}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn edit_loop() {
    let src = r"
record Counter
  value: Int
end
function entry(edit count: Int, edit c: Counter, n: Int)
  requires count == 0 and c.value == 0 and n >= 0
  ensures count == old(count) + n and c.value == n
  for i in 0..n
    invariant count == i and c.value == i
    count = count + 1
    c.value = count
  end
end
";
    let driver = r"
#include <stdint.h>
extern void entry(int64_t*, int64_t*, int64_t);
int main(void) {
    int64_t count = 0, record = 0;
    entry(&count, &record, 4);
    return count != 4 || record != 4;
}
";
    for source in [src.to_owned(), src.replace("for i in 0..n", "while count < n")
        .replace("count == i and c.value == i", "0 <= count and count <= n and c.value == count\n    decreases n - count")] {
        check("edit_loop", &source, driver, false, |report, built| {
            site(report, "entry#", "ensures clause 0", true);
            assert!(built.contains("entry ensures 0"), "{built}");
        });
    }
}

#[test]
fn false_callee() {
    let bad = WINDOW.replace("ensures ringValid(result.ring)", "ensures result.ring.next == 0");
    check("false_post", &bad, RUN, true, |report, built| {
        site(report, "ringPush#", "ensures clause 0", false);
        assert!(!built.contains("ringPush ensures 0"), "{built}");
    });
}

const GUARDED: &str = r"
function entry(edit s: Slice<Int>, d: Int) returns Int
  var i = 0
  var x = d
  while i < sliceLength(s)
    invariant i >= 0
    decreases sliceLength(s) - i
    x = x + sliceGet(s, i)
    i = i + 1
  end
  return x
end
";

#[test]
fn invalid_while_measures() {
    for (label, rank) in [("while_neg_dec", "-1"), ("while_infinite", "1"),
        ("while_inc_dec", "i"), ("while_fault_dec", "1 / d")] {
        let mut src = GUARDED.replace("sliceLength(s) - i", rank);
        if label == "while_infinite" {
            src = src.replace("i < sliceLength(s)", "true").replace("i >= 0", "true")
                .replace("i = i + 1", "i = i + 0");
        }
        check(label, &src, "int main(void) { return 0; }", false, |report, built| {
            site(report, "entry#", "SliceBounds in body", false);
            site(report, "entry#", "AddOverflow in body", false);
            assert!(!report.lines().any(|l| l.starts_with("PROVED") && l.contains("in body")), "{label} {report}");
            assert!(built.contains("proved body checks elided: none"), "{label} {built}");
        });
    }
}

#[test]
fn valid_while_keeps_unsafe_add() {
    let driver = r"
#include <stdint.h>
typedef struct { int64_t *base, len, list; } View;
extern int64_t entry(View*, int64_t);
int main(void) {
    int64_t one = 1;
    return entry(&(View){ &one, 1, 0 }, INT64_MAX);
}
";
    check("mixed_while", GUARDED, driver, true, |report, built| {
        site(report, "entry#", "SliceBounds in body", true);
        site(report, "entry#", "AddOverflow in body", true);
        site(report, "entry#", "AddOverflow in body", false);
        assert_eq!(report.lines().filter(|l| l.starts_with("PROVED  kernel") && l.contains("Contract in body")).count(), 2, "{report}");
        assert!(built.contains("entry: 4 body check(s)"), "{built}");
    });
    // A retained postcondition permits proof but blocks LLVM body elision.
    let post = GUARDED.replace("  var i", "  ensures sliceLength(s) == old(sliceLength(s))\n  var i");
    check("mixed_post", &post, driver, true, |report, built| {
        site(report, "entry#", "SliceBounds in body", true);
        site(report, "entry#", "AddOverflow in body", false);
        assert!(built.contains("proved body checks elided: none"), "{built}");
    });
}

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
fn check_fast_loop(f: &str) {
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
    let cmp = entry.iter().find(|l| l.contains("icmp ") && l.contains("131762457669353940"))
        .expect("i64::MAX / 7 guard");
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
    check_fast_loop(body(&opt, "guarded"));
}

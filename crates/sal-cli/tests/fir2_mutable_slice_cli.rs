//! A forged post-state or a neighboring site must never authorize a store.

#![cfg(unix)]

mod backend_parity;

use std::os::unix::process::ExitStatusExt;
use std::path::Path;
use std::process::Command;

const GOOD: &str = r"
function writeWord(edit b: Slice<Int>, at: Int, v0: Int) returns Unit
 requires at >= 0 and at <= sliceLength(b) - 4
 ensures sliceGet(b, at) == v0
 sliceSet(edit b, at, v0)
 sliceSet(edit b, at + 1, 11)
 sliceSet(edit b, at + 2, 12)
 sliceSet(edit b, at + 3, 13)
end

function fill(edit s: Slice<Int>) returns Unit
 ensures sliceLength(s) == old(sliceLength(s))
 for i in 0..sliceLength(s)
   sliceSet(edit s, i, i)
 end
end

function options(edit s: Slice<Option<UInt64>>, v: Option<UInt64>) returns Unit
 ensures sliceLength(s) == old(sliceLength(s))
 for i in 0..sliceLength(s)
   sliceSet(edit s, i, v)
 end
end

function pair(edit a: Slice<Int>, edit b: Slice<Int>, n: Int) returns Unit
 requires n >= 0 and n <= sliceLength(a) and n <= sliceLength(b)
 ensures sliceLength(a) == old(sliceLength(a)) and sliceLength(b) == old(sliceLength(b))
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   sliceSet(edit a, k, k)
   sliceSet(edit b, k, 42)
   k = k + 1
 end
end

function stop(edit s: Slice<Int>, flag: Bool) returns Unit
 for i in 0..sliceLength(s)
   sliceSet(edit s, i, 7)
   if flag
     return
   end
   break
 end
end

record Entry
  value: Int
  flag: Bool
end

function putEntry(edit s: Slice<Entry>, x: Entry) returns Unit
 requires sliceLength(s) > 0
 ensures sliceGet(s, 0).value == x.value
 sliceSet(edit s, 0, x)
end

function mark(edit s: Slice<Bool>, i: Int) returns Unit
 requires i >= 0 and i < sliceLength(s)
 ensures sliceGet(s, i)
 sliceSet(edit s, i, true)
end
";

const BAD: &str = r"
function past(edit s: Slice<Int>) returns Unit
 for i in 0..sliceLength(s)
   sliceSet(edit s, i + 1, 0)
 end
end

function falsePost(edit s: Slice<Int>) returns Unit
 requires sliceLength(s) > 0
 ensures sliceGet(s, 0) == 99
 sliceSet(edit s, 0, 42)
end

function havoc(edit s: Slice<Int>) returns Unit
 requires sliceLength(s) > 0
 ensures sliceGet(s, 0) == old(sliceGet(s, 0))
 for i in 0..sliceLength(s)
   sliceSet(edit s, i, 42)
 end
end

function second(edit s: Slice<Int>, i: Int) returns Unit
 requires i >= 0
 requires i < sliceLength(s)
 sliceSet(edit s, i, 1)
 sliceSet(edit s, sliceLength(s), 2)
end
";

const HARNESS: &str = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
struct view { int64_t *base; int64_t len, list; };
extern void writeWord(struct view *, int64_t, int64_t);
extern void fill(struct view *);
extern void pair(struct view *, struct view *, int64_t);
extern void stop(struct view *, _Bool);
extern void past(struct view *);
extern void second(struct view *, int64_t);
extern void falsePost(struct view *);
extern void havoc(struct view *);

int main(int argc, char **argv) {
  int64_t x[] = {0,0,0,0,0}, y[] = {0,0,0,0,0};
  struct view a = {x, 5, 0}, b = {y, 5, 0};
  if (argc != 2) return 1;
  switch (atoi(argv[1])) {
    case 0:
      writeWord(&a, 1, 10);
      if (x[0] || x[1]!=10 || x[2]!=11 || x[3]!=12 || x[4]!=13) return 2;
      fill(&a);
      for (int i=0; i<5; i++) if (x[i]!=i) return 3;
      stop(&a, 0);
      stop(&b, 1);
      if (x[0]!=7 || x[1]!=1 || y[0]!=7 || y[1]!=0) return 4;
      for (int i=0; i<5; i++) x[i]=-1;
      pair(&a, &b, 5);
      for (int i=0; i<5; i++) printf("%lld:%lld\n", (long long)x[i], (long long)y[i]);
      return 0;
    case 1: a.len=-1; fill(&a); break;
    case 2: a.list=1; fill(&a); break;
    case 3: past(&a); break;
    case 4: second(&a, 0); break;
    case 5: falsePost(&a); break;
    case 6: havoc(&a); break;
  }
  return 5;
}
"#;

fn sal(dir: &Path, args: &[&str]) -> (String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(dir)
        .env("SAL_CACHE_KEY_FILE", dir.join("key"))
        .args(args).output().expect("sal");
    let stdout = String::from_utf8(out.stdout).expect("stdout");
    let stderr = String::from_utf8(out.stderr).expect("stderr");
    assert!(out.status.success(), "{args:?}\n{stdout}\n{stderr}");
    (stdout, stderr)
}

fn prove_build(dir: &Path, source: &str, entries: &[&str], obj: &str) -> (String, String) {
    std::fs::write(dir.join("stores.sal"), source).expect("source");
    if source == GOOD {
        sal(dir, &["emit", "lean", "--prove", "-o", "stores.lean", "stores.sal"]);
    }
    let (report, _) = sal(dir, &["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "proofs", "stores.sal"]);
    let mut args = vec!["build", "--release", "--proofs", "proofs"];
    for entry in entries {
        args.extend(["--entry", entry]);
    }
    args.extend(["stores.sal", "-o", obj]);
    let (msg, note) = sal(dir, &args);
    (report, format!("{msg}{note}"))
}

fn certified(dir: &Path) {
    let counts = [("writeWord", 7), ("fill", 1), ("options", 1), ("pair", 4), ("stop", 1), ("putEntry", 1), ("mark", 1)];
    let (report, built) = prove_build(dir, GOOD, &counts.map(|(f, _)| f), "good.o");
    assert_eq!(report.matches("PROVED  kernel").count(), 28, "{report}");
    assert_eq!(report.matches("SliceBounds in body").count(), 11, "{report}");
    let facts = std::fs::read_to_string(dir.join("proofs")).expect("proofs");
    assert_eq!(facts.matches(" certified").count(), 28);
    for (f, count) in counts {
        assert!(built.contains(&format!("{f}: {count} body check(s)")), "{built}");
    }
    let (ir, _) = sal(dir, &["emit", "llvm", "--proofs", "proofs", "--entry", "fill", "stores.sal"]);
    assert!(!ir.contains("icmp uge i64"), "{ir}");
    assert!(ir.contains("icmp slt i64") && ir.contains("icmp ne i64"), "{ir}");
}

fn rejected(dir: &Path) {
    let (report, built) = prove_build(dir, BAD, &["past", "falsePost", "havoc", "second"], "bad.o");
    for site in ["past#s1  SliceBounds", "second#s1  SliceBounds", "falsePost#s2  ensures", "havoc#s3  ensures"] {
        assert!(report.lines().any(|line| line.starts_with("UNKNOWN") && line.contains(site)), "{report}");
    }
    assert!(report.contains("PROVED  kernel second#s0  SliceBounds"), "{report}");
    assert!(built.contains("second: 1 body check(s)"), "{built}");
    let (ir, _) = sal(dir, &["emit", "llvm", "--proofs", "proofs", "--entry", "second", "stores.sal"]);
    assert_eq!(ir.matches("icmp uge i64").count(), 1, "{ir}");
}

#[test]
fn certified_stores_and_hostile_calls() {
    if !backend_parity::lean_available() { return; }
    let Some(clang) = sal_codegen::llvm::find_clang() else { return };
    let dir = backend_parity::temp_dir("mutable-slice");
    certified(&dir);
    rejected(&dir);
    std::fs::write(dir.join("check.c"), HARNESS).expect("harness");
    let link = Command::new(clang).current_dir(&dir)
        .args(["check.c", "good.o", "bad.o", "-o", "check"]).status().expect("link");
    assert!(link.success());
    let run = |case: i32| Command::new(dir.join("check")).current_dir(&dir).arg(case.to_string()).output().expect("run");
    let out = run(0);
    assert!(out.status.success(), "{out:?}");
    assert_eq!(out.stdout, b"0:42\n1:42\n2:42\n3:42\n4:42\n");
    for case in 1..=6 {
        assert_eq!(run(case).status.signal(), Some(6), "expected SIGABRT in case {case}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

//! Cross-function proof reuse, including a loop result and an edit post-state.

#![cfg(unix)]

mod backend_parity;

use std::os::unix::process::ExitStatusExt;
use std::process::Command;
use backend_parity::temp_dir;
use sal_codegen::llvm::find_clang;

const SOURCE: &str = r"
function attach(edit s: Slice<Int>, v: Int) returns Int
  requires sliceLength(s) > 0
  ensures sliceGet(s, 0) == v
  ensures result == v
  sliceSet(edit s, 0, v)
  return v
end
function below(n: Int) returns Int
  requires n >= 0
  ensures result == n
  var k = 0
  while k < n
    invariant k >= 0 and k <= n
    decreases n - k
    k = k + 1
  end
  return k
end
function shapeStep(edit s: Slice<Int>, n: Int) returns Int
  requires sliceLength(s) > 0
  requires n >= 0
  ensures sliceGet(s, 0) == n
  ensures result == n
  let v = below(n)
  return attach(edit s, v)
end
record Stamps
  exact: UInt128
  tolerant: UInt128
end
function settle(st: Stamps, go: Bool, now: UInt128) returns Stamps
  requires st.exact <= st.tolerant and st.tolerant <= now
  ensures result.exact <= result.tolerant and result.tolerant <= now
  if go
    return Stamps(exact: now, tolerant: now)
  end
  return st
end
function benchCheck(n: Int) returns Int
  var st = Stamps(exact: 0, tolerant: 0)
  for i in 0..n
    invariant st.exact <= st.tolerant and st.tolerant <= (i as UInt128) + 2
    let now = (i as UInt128) + 2
    st = settle(st, (i % 3) == 0, now)
  end
  return 0
end
";

#[test]
fn modular_calls() {
    if !backend_parity::lean_available() { return; }
    let Some(clang) = find_clang() else { return };
    let dir = temp_dir("modular");
    std::fs::write(dir.join("calls.sal"), SOURCE).expect("source");
    let sal = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
        let msg = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        assert!(out.status.success(), "{msg}");
        msg
    };
    let harness = r"
#include <stdint.h>
typedef struct { int64_t *base, len, list; } View;
extern int64_t benchCheck(int64_t), shapeStep(View*, int64_t);
int main(int argc, char **argv) {
    int64_t n = 1;
    View v = { &n, 1, 0 };
    if (argc == 1) return benchCheck(4);
    return shapeStep(&v, 5) != 5 || n != 5;
}
";
    std::fs::write(dir.join("check.c"), harness).expect("C harness");
    for good in [true, false] {
        if !good {
            let mutant = SOURCE.replace("st.exact <= st.tolerant and st.tolerant <= (i", "st.exact < st.tolerant and st.tolerant <= (i")
                .replace("ensures sliceGet(s, 0) == n", "ensures sliceGet(s, 0) != n");
            std::fs::write(dir.join("calls.sal"), mutant).expect("mutant");
        }
        let report = sal(&["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "facts", "calls.sal"]);
        let built = sal(&["build", "--release", "--proofs", "facts", "--entry", "benchCheck", "--entry", "shapeStep", "calls.sal", "-o", "calls.o"]);
        for (owner, kind, clause) in [
            ("benchCheck#", "requires 0 of `settle`", "settle requires 0"),
            ("shapeStep#", "  ensures clause 0", "shapeStep ensures 0"),
        ] {
            let row = report.lines().find(|l| l.contains(owner) && l.contains(kind)).expect("missing obligation");
            assert!(row.starts_with(if good { "PROVED  kernel" } else { "UNKNOWN" }), "{report}");
            assert_eq!(built.contains(clause), good, "{built}");
        }
        assert!(built.contains("shapeStep ensures 1"), "{built}");
        let link = Command::new(&clang).current_dir(&dir).args(["check.c", "calls.o", "-o", "check"]).status().expect("link");
        assert!(link.success());
        for args in [&[][..], &["shape"][..]] {
            let status = Command::new(dir.join("check")).current_dir(&dir).args(args).status().expect("run");
            if good { assert!(status.success()); } else { assert_eq!(status.signal(), Some(6)); }
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

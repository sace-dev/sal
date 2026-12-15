//! Regression tests for Bug #26 (C11/WGSL/ST left-to-right evaluation order),
//! Bug #27 (C11 `let _ = expr` under `-Wall -Wextra -Werror`), and lazy short-circuiting.

mod common;

use common::{TempDir, check_sal};
use sal_emit::emit::{CEmitOptions, emit_c_with_options};
use sal_emit::{EmitTarget, emit_module};
use std::fs;
use std::process::Command;

const EVAL_ORDER_SAL: &str = "\
record Pair
  a: Int32
  b: Int32
end

choice TwoOrNone
  NoneVal
  Two(a: Int32, b: Int32)
end

function evalBump(edit ctr: Int32, delta: Int32) returns Int32
  effects none
do
  ctr = ctr + delta
  return ctr
end

function bumpBox(edit b: Pair, delta: Int32) returns Int32
  effects none
do
  b.a = b.a + delta
  return b.a
end

function prog15Expr() returns Int32
  effects none
do
  let mut ctr: Int32 = 0
  let p1: Int32 = evalBump(edit ctr, 10) + (evalBump(edit ctr, 20) * evalBump(edit ctr, 3))
  let p2: Int32 = evalBump(edit ctr, 1) * 35 + evalBump(edit ctr, 2)
  return p1 + p2 - 18
end

function readAndEditOrder() returns Int32
  effects none
do
  let mut ctr: Int32 = 5
  let r1: Int32 = ctr + evalBump(edit ctr, 10)
  let r2: Int32 = evalBump(edit ctr, 4) + ctr
  let mut boxIn: Pair = Pair(a: 2, b: 9)
  let r3: Int32 = boxIn.a * 100 + bumpBox(edit boxIn, 5)
  let pa: Int32 = evalBump(edit ctr, 1)
  let p: Pair = Pair(a: pa, b: evalBump(edit ctr, 2))
  let ca: Int32 = evalBump(edit ctr, 3)
  let c: TwoOrNone = Two(a: ca, b: evalBump(edit ctr, 4))
  let mut csum: Int32 = 0
  match c
    case Two(x, y)
      csum = x * 10 + y
    case NoneVal
      csum = -1
  end
  return r1 * 1000 + r2 + r3 + p.a * 10 + p.b + csum
end

function shortCircuitSafe(z: Int32, edit ctr: Int32) returns Int32
  effects none
do
  let mut score: Int32 = 0
  if (z != 0) and ((100 / z) > 0)
    score = score + 1
  end
  if (z == 0) or ((100 / z) > 0)
    score = score + 2
  end
  if (z != 0) and ((evalBump(edit ctr, 1) + evalBump(edit ctr, 2)) > 0)
    score = score + 4
  end
  return score
end

function whileCondMultiCall() returns Int32
  effects none
do
  let mut ctr: Int32 = 0
  let mut iters: Int32 = 0
  while (evalBump(edit ctr, 1) + evalBump(edit ctr, 2)) < 20
    iters = iters + 1
  end
  return iters * 100 + ctr
end
";

const DISCARD_SAL: &str = "\
record Boxed
  v: Int32
end

function bumpVal(edit ctr: Int32, delta: Int32) returns Int32
  effects none
do
  ctr = ctr + delta
  return ctr
end

function bumpUnit(edit ctr: Int32, delta: Int32) returns Unit
  effects none
do
  ctr = ctr + delta
end

function discardMany(start: Int32) returns Int32
  effects none
do
  let mut ctr: Int32 = start
  let _ = bumpVal(edit ctr, 1)
  let _: Int32 = bumpVal(edit ctr, 2)
  let _ = bumpVal(edit ctr, 3) + bumpVal(edit ctr, 4)
  let _ = bumpUnit(edit ctr, 5)
  let _: Unit = bumpUnit(edit ctr, 6)
  let _ = Boxed(v: bumpVal(edit ctr, 7))
  let _ = 42
  return ctr
end
";

fn compile_and_run_c(tag: &str, c_src: &str, c_main: &str) {
    let dir = TempDir::new(tag);
    let src_path = dir.path().join("prog.c");
    fs::write(&src_path, format!("{c_src}\n{c_main}\n")).expect("write C source");
    for (idx, compiler) in common::available_c_compilers().into_iter().enumerate() {
        let bin_path = dir.path().join(format!("prog_{idx}"));
        let compile = Command::new(compiler)
            .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2"])
            .arg(&src_path)
            .arg("-o")
            .arg(&bin_path)
            .output()
            .expect("spawn C compiler");
        assert!(
            compile.status.success(),
            "{compiler} failed for {tag}:\nstderr:\n{}\n--- source ---\n{c_src}",
            String::from_utf8_lossy(&compile.stderr),
        );
        let run = Command::new(&bin_path).output().expect("run compiled C binary");
        assert!(
            run.status.success(),
            "{compiler} binary failed for {tag} (code={:?}):\nstdout:\n{}\nstderr:\n{}",
            run.status.code(),
            String::from_utf8_lossy(&run.stdout),
            String::from_utf8_lossy(&run.stderr),
        );
    }
}

#[test]
fn c11_bug26_eval_order_short_circuit_and_loops_match_left_to_right() {
    let module = check_sal(EVAL_ORDER_SAL);
    let c_src = emit_module(&module, EmitTarget::C).expect("emit C11");

    // No single C statement may contain two `evalBump(` calls.
    for line in c_src.lines() {
        assert!(
            line.matches("evalBump(").count() <= 1,
            "unsequenced multi-call line in C11:\n{line}\n--- full ---\n{c_src}",
        );
    }
    let p10 = c_src.find("evalBump(&ctr, ((int32_t)(10LL)))").expect("evalBump(10)");
    let p20 = c_src.find("evalBump(&ctr, ((int32_t)(20LL)))").expect("evalBump(20)");
    let p3 = c_src.find("evalBump(&ctr, ((int32_t)(3LL)))").expect("evalBump(3)");
    assert!(p10 < p20 && p20 < p3, "Program #15 calls out of order:\n{c_src}");

    // Sibling call/constructor arguments may not alias an `edit` (P0-5), so the
    // left-to-right checks sequence the edits through binary operands instead.
    // Left-to-right hand calculation:
    // - prog15Expr:
    //   p1 = 10 + (30 * 33) = 1000 (ctr = 33)
    //   p2 = 34 * 35 + 36 = 1226 (ctr = 36)
    //   return 1000 + 1226 - 18 = 2208
    // - readAndEditOrder:
    //   r1 = 5 + 15 = 20 (ctr = 15)
    //   r2 = 19 + 19 = 38 (ctr = 19)
    //   r3 = old box.a=2 * 100 + bumpBox=7 = 207
    //   p = Pair(20, 22) -> 20 * 10 + 22 = 222 (ctr = 22)
    //   c = Two(25, 29) -> 25 * 10 + 29 = 279 (ctr = 29)
    //   total = 20*1000 + 38 + 207 + 222 + 279 = 20746
    // - whileCondMultiCall:
    //   iter 1: evalBump(1)=1 + evalBump(2)=3 -> 4 < 20 (iters=1, ctr=3)
    //   iter 2: evalBump(1)=4 + evalBump(2)=6 -> 10 < 20 (iters=2, ctr=6)
    //   iter 3: evalBump(1)=7 + evalBump(2)=9 -> 16 < 20 (iters=3, ctr=9)
    //   iter 4: evalBump(1)=10 + evalBump(2)=12 -> 22 >= 20 (break, iters=3, ctr=12)
    //   return 3 * 100 + 12 = 312
    let c_main = r#"
#include <stdio.h>
int main(void) {
    int32_t r15 = prog15Expr();
    if (r15 != 2208) { fprintf(stderr, "prog15=%d\n", r15); return 1; }
    int32_t rord = readAndEditOrder();
    if (rord != 20746) { fprintf(stderr, "rord=%d\n", rord); return 2; }
    int32_t ctr0 = 0;
    int32_t sc0 = shortCircuitSafe(0, &ctr0);
    if (sc0 != 2 || ctr0 != 0) { fprintf(stderr, "sc0=%d ctr0=%d\n", sc0, ctr0); return 3; }
    int32_t ctr1 = 0;
    int32_t sc1 = shortCircuitSafe(5, &ctr1);
    if (sc1 != 7 || ctr1 != 3) { fprintf(stderr, "sc1=%d ctr1=%d\n", sc1, ctr1); return 4; }
    int32_t wl = whileCondMultiCall();
    if (wl != 312) { fprintf(stderr, "wl=%d\n", wl); return 5; }
    return 0;
}
"#;
    compile_and_run_c("bug26_eval_order", &c_src, c_main);

    // Also verify fault-flag mode keeps short-circuit z == 0 fault-free.
    let c_flag = emit_c_with_options(
        &module,
        CEmitOptions { emit_header: false, fault_flag: true },
    )
    .expect("emit C11 fault-flag");
    let flag_main = r#"
int main(void) {
    int32_t ctr = 0;
    if (shortCircuitSafe(0, &ctr) != 2 || ctr != 0 || sal_fault != 0) return 1;
    if (prog15Expr() != 2208 || sal_fault != 0) return 2;
    return 0;
}
"#;
    compile_and_run_c("bug26_fault_flag", &c_flag, flag_main);
}

#[test]
fn c11_bug27_wildcard_let_discards_compile_cleanly_under_werror() {
    let module = check_sal(DISCARD_SAL);
    let c_src = emit_module(&module, EmitTarget::C).expect("emit C11 discard");
    assert!(!c_src.contains("int32_t _ ="), "must not emit unused `_` local:\n{c_src}");
    assert!(!c_src.contains("void _ ="), "must not emit `void _` local:\n{c_src}");
    assert!(c_src.contains("(void)("), "expected `(void)(...)` discard:\n{c_src}");

    let c_main = r#"
#include <stdio.h>
int main(void) {
    int32_t r = discardMany(10);
    // 10 + 1 + 2 + 3 + 4 + 5 + 6 + 7 = 38
    if (r != 38) { fprintf(stderr, "discard=%d\n", r); return 1; }
    return 0;
}
"#;
    compile_and_run_c("bug27_discard", &c_src, c_main);
}

#[test]
fn wgsl_and_st_sequence_program15_eval_order_left_to_right() {
    let src = "\
function evalBump(edit ctr: Int32, delta: Int32) returns Int32
  effects none
do
  ctr = ctr + delta
  return ctr
end

function prog15() returns Int32
  effects none
do
  let mut ctr: Int32 = 0
  let p1: Int32 = evalBump(edit ctr, 10) + (evalBump(edit ctr, 20) * evalBump(edit ctr, 3))
  let p2: Int32 = evalBump(edit ctr, 1) * 10 + evalBump(edit ctr, 2)
  return p1 + p2
end
";
    let module = check_sal(src);

    let wgsl = emit_module(&module, EmitTarget::Wgsl).expect("emit WGSL");
    for line in wgsl.lines() {
        assert!(
            line.matches("evalBump(").count() <= 1,
            "WGSL emitted unsequenced multi-call line:\n{line}\n--- full ---\n{wgsl}",
        );
    }

    let st = emit_module(&module, EmitTarget::St).expect("emit ST");
    for line in st.lines() {
        assert!(
            line.matches("evalBump(").count() <= 1,
            "ST emitted unsequenced multi-call line:\n{line}\n--- full ---\n{st}",
        );
    }
    assert!(st.contains("SAL_TEMP_0 := evalBump("), "ST must sequence calls via temps:\n{st}");
}

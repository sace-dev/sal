//! SAL audit #10: a Cranelift JIT runtime trap reports its SAL source line / column and the
//! failing contract clause, expression, cast or index, while keeping the `TrapCode` short name
//! (`overflow`, `contract violated`, ..) every older caller matches on, and AOT objects never
//! see a trap site.

mod common;

use common::check_sal;
use sal_native::jit::proofs::proved_clif_text;
use sal_native::jit::{JitError, compile_module_native};

const SRC: &str = "\
function add(a: Int32, b: Int32) returns Int32\n  let c = a + b\n  return c\nend\n\
function nonNeg(x: Int) returns Int\n  requires x >= 0\ndo\n  return x\nend\n\
function grows(x: Int) returns Int\n  ensures result > x\ndo\n  return x\nend\n\
function pick(i: Int) returns Int\n  let a = [10, 20, 30, i]\n  return arrayGet(a, i)\nend\n\
function narrow(x: Int) returns Int\n  let y = x as Int8\n  return y as Int\nend\n\
function quot(a: Int, b: Int) returns Int\n  let s = a + 1\n  return (s - 1) / b\nend\n\
function outer(a: Int32) returns Int32\n  return add(a, a)\nend\n";

/// The `RuntimeTrap` message of `f(args)` (every other outcome is a test failure).
fn trap(f: &str, args: &[i64]) -> String {
    let jit = compile_module_native(&check_sal(SRC)).expect("compile SRC");
    match jit.call_i64(f, args) {
        Err(JitError::RuntimeTrap { message, .. }) => message,
        other => panic!("`{f}{args:?}` must trap, got {other:?}"),
    }
}

#[test]
fn traps_report_line_column_and_the_failing_expression_or_clause() {
    assert_eq!(trap("nonNeg", &[-1]), "contract violated at line 6:3 in `nonNeg` (`requires x >= 0`)");
    assert_eq!(trap("grows", &[4]), "contract violated at line 13:3 in `grows` (`ensures result > x`)");
    assert_eq!(trap("pick", &[4]), "index out of bounds at line 17:3 in `pick` (`arrayGet(a, i)`)");
    assert_eq!(trap("pick", &[-1]), "index out of bounds at line 17:3 in `pick` (`arrayGet(a, i)`)");
    assert_eq!(trap("narrow", &[300]), "cast out of range at line 20:3 in `narrow` (`x as Int8`)");
    assert_eq!(trap("quot", &[1, 0]), "division by zero at line 25:3 in `quot` (`(s - 1) / b`)");
    assert_eq!(trap("quot", &[i64::MIN, -1]), "overflow at line 25:3 in `quot` (`(s - 1) / b`)");
    assert_eq!(trap("quot", &[i64::MAX, 1]), "overflow at line 24:3 in `quot` (`a + 1`)");
}

// @sace-calls trap_sites
#[test]
fn narrow_and_nested_traps_name_the_innermost_site_and_keep_the_error_display() {
    let jit = compile_module_native(&check_sal(SRC)).expect("compile SRC");
    let err = jit.call_i32("add", &[i32::MAX, 1]).expect_err("Int32 overflow traps");
    assert_eq!(err.to_string(), "runtime arithmetic or trap error in `add`: overflow at line 2:3 in `add` (`a + b`)");
    let nested = jit.call_i32("outer", &[i32::MAX]).expect_err("the callee's overflow propagates");
    assert!(nested.to_string().contains("overflow at line 2:3 in `add` (`a + b`)"), "{nested}");
    assert_eq!(jit.call_i32("add", &[1, 2]).expect("no trap"), 3, "a non-trapping call is unchanged");
    assert!(jit.trap_sites().iter().all(|s| s.line > 0 && !s.function.is_empty()), "{:?}", jit.trap_sites());
}

#[test]
fn aot_lowering_registers_no_trap_site() {
    let clif = proved_clif_text(&check_sal(SRC), None, None).expect("AOT CLIF");
    for (name, text) in &clif {
        assert!(!text.contains("sal_rt_set_trap_site") && !text.contains("cold"), "AOT `{name}` must keep unlocated traps:\n{text}");
    }
}

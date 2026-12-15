//! SAL-MIR unification red-team regressions for the native (Cranelift JIT) backend: `ensures`
//! must never read a shadowing local as a parameter (P0-1) nor a `take` parameter the body
//! already moved and zeroed (P0-2), and boxes of runtime objects fail closed at any depth
//! (P1-4). Successful calls (and the snapshot-guarded contract traps) must leave zero live
//! runtime allocations. (P1-5, out-of-range narrow `match` literals, is checker-rejected SAL:
//! its JIT regression rewrites `SAL-MIR` directly in `jit/control.rs`.)

mod common;

use common::{check_sal, lock_and_reset};
use sal_native::jit::compile_module_native;
use sal_mir::mir::lower_module_to_mir;
use sal_native::runtime::sal_rt_live_allocations;

/// P0-1: a local shadowing parameter `x` is returned; `ensures` must still read the parameter.
const SHADOW_SAME: &str = r"function shadowSame(x: Own<Int>) returns Own<Int>
  effects [alloc]
  ensures unbox(x) == 1 and unbox(result) == 2
do
  let x = own(2)
  return x
end
function runShadowSame(k: Int) returns Int effects [alloc]
  let p = own(k)
  let r = shadowSame(p)
  return unbox(r)
end
";

/// P0-1 with a parameter whose type differs from the shadowing local's.
const SHADOW_DIFF: &str = r"function shadowDiff(x: Int) returns Own<Int>
  effects [alloc]
  ensures x > 0 and unbox(result) == 2
do
  let x = own(2)
  return x
end
function runShadowDiff(k: Int) returns Int effects [alloc]
  let r = shadowDiff(k)
  return unbox(r)
end
";

/// P0-2: `take` parameters moved inside a constructor, into earlier calls, and before or
/// after an early `try` return, all read by `ensures`.
const TAKE_ENSURES: &str = r"record Wrap
  v: Own<Int>
end
function wrapTake(take x: Own<Int>) returns Wrap
  effects [alloc]
  ensures unbox(x) == 42 and unbox(result.v) == 42
do
  return Wrap(v: take x)
end
function runWrapTake(k: Int) returns Int effects [alloc]
  let o = own(k)
  let w = wrapTake(take o)
  return unbox(w.v)
end
function sink(take a: Own<Int>) returns Int effects [alloc]
  return unbox(a)
end
function moveEarlier(take x: Own<Int>, take y: Own<Int>) returns Int
  effects [alloc]
  ensures unbox(x) == 1 and unbox(y) == 2 and result == 3
do
  let a = sink(take x)
  let b = sink(take y)
  return a + b
end
function runMoveEarlier(k: Int) returns Int effects [alloc]
  let x = own(1)
  let y = own(k)
  return moveEarlier(take x, take y)
end
function res(k: Int) returns Result<Int, Int>
  if k == 0
    return Err(9)
  end
  return Ok(k)
end
function tryTake(take x: Own<Int>, k: Int) returns Result<Int, Int>
  effects [alloc]
  ensures unbox(x) == 7
do
  let v = try res(k)
  return Ok(sink(take x) + v)
end
function runTryTake(k: Int) returns Int effects [alloc]
  let x = own(7)
  return match tryTake(take x, k)
    case Ok(v)
      v
    case Err(e)
      0 - e
  end
end
";

/// Compiles `src`, runs `name(arg)` and checks the result and that nothing stayed allocated.
fn run_clean(src: &str, name: &str, arg: i64, want: i64) {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(src)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    assert_eq!(compiled.call_i64(name, &[arg]).ok(), Some(want), "{name}({arg})");
    assert_eq!(sal_rt_live_allocations(), 0, "{name}({arg}) leaked runtime allocations");
}

/// Runs `name(arg)`, expects a runtime trap, and (when `clean`) zero live allocations after it.
fn run_trap(src: &str, name: &str, arg: i64, clean: bool) {
    let _guard = lock_and_reset();
    let compiled = compile_module_native(&check_sal(src)).unwrap_or_else(|e| panic!("JIT compile: {e}"));
    let got = compiled.call_i64(name, &[arg]);
    assert!(got.is_err(), "{name}({arg}) must trap, got {got:?}");
    if clean {
        assert_eq!(sal_rt_live_allocations(), 0, "{name}({arg}) leaked runtime allocations on its contract trap");
    }
}

#[test]
fn p0_1_shadowing_local_is_not_the_ensures_parameter() {
    run_clean(SHADOW_SAME, "runShadowSame", 1, 2);
    run_trap(SHADOW_SAME, "runShadowSame", 5, false);
    run_clean(SHADOW_DIFF, "runShadowDiff", 3, 2);
    run_trap(SHADOW_DIFF, "runShadowDiff", -1, false);
}

#[test]
fn p0_2_ensures_reads_snapshots_of_moved_take_params() {
    run_clean(TAKE_ENSURES, "runWrapTake", 42, 42);
    run_trap(TAKE_ENSURES, "runWrapTake", 41, true);
    run_clean(TAKE_ENSURES, "runMoveEarlier", 2, 3);
    run_trap(TAKE_ENSURES, "runMoveEarlier", 5, true);
    run_clean(TAKE_ENSURES, "runTryTake", 3, 10);
    run_clean(TAKE_ENSURES, "runTryTake", 0, -9);
}

#[test]
fn p1_4_nested_unboxable_payloads_fail_closed_on_mir_and_jit() {
    let src = "record BoxWrap\n  b: Own<List<Int>>\nend\nfunction cloneWrap(w: BoxWrap) returns BoxWrap effects [alloc]\n  return w\nend\n";
    let bytes = "record Deep\n  inner: Array<Own<Bytes>, 2>\nend\nchoice Holder\n  Has(d: Deep)\n  Empty\nend\nfunction holderTag(h: Holder) returns Int\n  return 0\nend\n";
    for program in [src, bytes] {
        let _guard = lock_and_reset();
        let module = check_sal(program);
        match lower_module_to_mir(&module, None) {
            Ok(_) => panic!("SAL-MIR must reject:\n{program}"),
            Err(e) => assert!(e.to_string().contains("cannot be boxed"), "MIR error `{e}` lacks `cannot be boxed`"),
        }
        match compile_module_native(&module) {
            Ok(_) => panic!("JIT must reject:\n{program}"),
            Err(e) => assert!(e.to_string().contains("cannot be boxed"), "JIT error `{e}` lacks `cannot be boxed`"),
        }
    }
}

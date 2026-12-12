//! Record-field, interprocedural, and loop-head range facts in the LLVM IR backend.
//!
//! * A record local's integer fields keep their ranges (`plan.last`), and a callee's record or
//!   integer result gets the ranges its body yields under the call site's argument facts.
//! * Writing the whole local, writing a field, lending the local to `edit`, and a loop head
//!   that changes a field all forget the field's old range.
//! * Loop-invariant fields (`b.w` below) survive the loop head, and accumulators updated in
//!   `if` arms or reset to a constant still get a guarded fast copy; an accumulator that
//!   starts near `Int::MAX` takes the checked copy and traps.
//!
//! Every case runs natively (LLVM `-O3` / `-Oz`) and is pinned against the Cranelift JIT.

mod common;

use common::check_sal;
use common::range_cases::{RangeCase, RangeOutcome, range_check_cases, range_fast_copy, range_fn_ir};
use sal_native::emit_module_llvm_ir;

const FIELD_FACTS_SAL: &str = "\
record Plan\n  last: UInt64\n  moves: Bool\nend\n\
record Box\n  v: Int\n  w: Int\nend\n\
record Ring\n  cap: UInt64\n  next: UInt64\nend\n\
function plan(place: UInt64, len: UInt64) returns Plan\n  requires place < len\n  let last = len - 1\n  return Plan(last: last, moves: place != last)\nend\n\
function code(flag: Bool) returns Int\n  return if flag\n    1\n  else\n    0\n  end\nend\n\
function slot(r: Ring, seq: UInt64) returns UInt64\n  return seq % r.cap\nend\n\
function grow(edit b: Box) returns Unit\n  b.v = b.v + 4611686018427387904\nend\n";

const FIELD_FNS_SAL: &str = "\
function planSum(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    let p = plan((i % 7) as UInt64, 7)\n    acc = acc + (code(p.moves) + (p.last as Int))\n  end\n  return acc\nend\n\
function nearMax(n: Int) returns Int\n  var acc = 9223372036854775000\n  for i in 0..n\n    let p = plan((i % 7) as UInt64, 7)\n    acc = acc + (p.last as Int)\n  end\n  return acc\nend\n\
function condSum(n: Int) returns Int\n  var acc = 0\n  var run: UInt64 = 0\n  for i in 0..n\n    if (i & 3) == 0\n      acc = acc + 2\n      run = run + 1\n    else if (i & 3) == 1\n      run = 0\n    end\n  end\n  return acc + (run as Int)\nend\n\
function slotSum(n: Int) returns Int\n  let r = Ring(cap: 16, next: 0)\n  var acc = 0\n  for i in 0..n\n    acc = acc + (slot(r, i as UInt64) as Int)\n  end\n  return acc\nend\n\
function fieldKnown() returns Int\n  let b = Box(v: 3, w: 4)\n  let small = (b.v * b.w) as Int8\n  return small as Int\nend\n\
function editField(k: Int) returns Int\n  var b = Box(v: 1, w: 0)\n  grow(edit b)\n  return b.v * k\nend\n\
function wholeWrite(x: Int) returns Int\n  var b = Box(v: 1, w: 0)\n  b = Box(v: x, w: 0)\n  return b.v * 2\nend\n\
function fieldWrite(x: Int) returns Int\n  var b = Box(v: 1, w: 1)\n  b.v = x\n  return b.v * 2 + b.w\nend\n\
function loopField(n: Int) returns Int\n  var b = Box(v: 0, w: 7)\n  for i in 0..n\n    b = Box(v: b.v * 2 + 1, w: b.w)\n  end\n  return b.v + b.w\nend\n\
function loopInvariant(n: Int) returns Int\n  var b = Box(v: 0, w: 7)\n  var acc = 0\n  for i in 0..n\n    b = Box(v: b.v + 1, w: b.w)\n    acc = acc + b.w\n  end\n  return acc\nend\n\
function staleChain(n: Int, big: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    var t = acc + 1\n    if i == 2\n      t = big\n    end\n    acc = t\n  end\n  return acc\nend\n\
record Update
  state: Ring
end
function update(r: Ring) returns Update
  return Update(state: Ring(cap: r.cap, next: r.next + 1))
end
function clobber(edit r: Ring) returns Unit
  r.cap = 0
end
function through(n: Int) returns Int
  var r = Ring(cap: 16, next: 0)
  var acc = 9223372036854775000
  for i in 0..n
    let u = update(r)
    r = u.state
    acc = acc + (slot(r, 15) as Int)
  end
  return acc
end
function lost(n: Int) returns Int
  var r = Ring(cap: 16, next: 0)
  var acc = 0
  for i in 0..n
    acc = acc + (slot(r, 15) as Int)
    r.cap = 0
  end
  return acc
end
function escaped(n: Int) returns Int
  var r = Ring(cap: 16, next: 0)
  var acc = 0
  for i in 0..n
    acc = acc + (slot(r, 15) as Int)
    clobber(edit r)
  end
  return acc
end
";

/// `true` when `ir` has no overflow intrinsic and no trap branch.
fn fields_trap_free(ir: &str) -> bool {
    !ir.contains("with.overflow") && !ir.contains("trap_label") && !ir.contains("@.sal.trap(")
}

#[test]
fn field_and_call_site_ranges_version_loops_and_never_outlive_a_write() {
    let src = format!("{FIELD_FACTS_SAL}{FIELD_FNS_SAL}");
    let ir = emit_module_llvm_ir(&check_sal(&src), None).expect("emit FIELD_FNS_SAL");
    // `plan(_, 7).last == 6` and `code` in 0..=1 bound the step; `slot(r, _)` with `r.cap == 16`
    // is in 0..=15; `if` arms and resets still bound `acc` and `run`; `b.w` stays 7.
    for name in ["planSum", "condSum", "slotSum", "loopInvariant"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("forfast") && f.contains("forchecked"), "{name} must be versioned:\n{f}");
    }
    for name in ["planSum", "condSum", "slotSum"] {
        let fast = range_fast_copy(range_fn_ir(&ir, name));
        assert!(fields_trap_free(fast), "{name} fast copy must be trap-free:\n{fast}");
    }
    assert!(fields_trap_free(range_fn_ir(&ir, "fieldKnown")), "3 * 4 fits Int8:\n{}", range_fn_ir(&ir, "fieldKnown"));
    let near = range_fn_ir(&ir, "nearMax");
    let guard = near.lines().find(|l| l.contains("icmp sle i64")).unwrap_or_else(|| panic!("no guard:\n{near}"));
    assert!(guard.ends_with(", 133"), "807 below Int::MAX in steps of 6 is safe for 133 iterations: `{guard}`");
    for name in ["editField", "wholeWrite", "fieldWrite", "loopField", "staleChain"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("with.overflow"), "{name} must keep its overflow check:\n{f}");
    }
    // `t` is reassigned in an arm, so `acc = t` is not `acc + 1`: no fast copy at all.
    let stale = range_fn_ir(&ir, "staleChain");
    assert!(!stale.contains("forfast"), "a reassigned temporary must not chain:\n{stale}");
    let through = range_fn_ir(&ir, "through");
    assert!(through.contains("forfast") && fields_trap_free(range_fast_copy(through)), "{through}");
    assert!(through.contains("forchecked") && through.contains("with.overflow"), "{through}");
    for name in ["lost", "escaped"] {
        let f = range_fn_ir(&ir, name);
        assert!(!f.contains("forfast") && !fields_trap_free(f), "{f}");
    }
    let cases: &[RangeCase] = &[
        ("through", &[53], RangeOutcome::V(9_223_372_036_854_775_795)),
        ("through", &[54], RangeOutcome::Trap),
        ("through", &[i64::MAX], RangeOutcome::Trap),
        ("lost", &[2], RangeOutcome::Trap),
        ("escaped", &[2], RangeOutcome::Trap),
        ("planSum", &[7], RangeOutcome::V(48)),
        ("planSum", &[1000], RangeOutcome::V(6858)),
        ("planSum", &[-3], RangeOutcome::V(0)),
        ("nearMax", &[100], RangeOutcome::V(9_223_372_036_854_775_600)),
        ("nearMax", &[134], RangeOutcome::V(9_223_372_036_854_775_804)),
        ("nearMax", &[135], RangeOutcome::Trap),
        ("nearMax", &[i64::MAX], RangeOutcome::Trap),
        ("condSum", &[8], RangeOutcome::V(4)),
        ("condSum", &[9], RangeOutcome::V(7)),
        ("condSum", &[10], RangeOutcome::V(6)),
        ("slotSum", &[32], RangeOutcome::V(240)),
        ("fieldKnown", &[], RangeOutcome::V(12)),
        ("editField", &[1], RangeOutcome::V(4_611_686_018_427_387_905)),
        ("editField", &[2], RangeOutcome::Trap),
        ("wholeWrite", &[5], RangeOutcome::V(10)),
        ("wholeWrite", &[4_611_686_018_427_387_904], RangeOutcome::Trap),
        ("fieldWrite", &[3], RangeOutcome::V(7)),
        ("fieldWrite", &[4_611_686_018_427_387_904], RangeOutcome::Trap),
        ("loopField", &[3], RangeOutcome::V(14)),
        ("loopField", &[62], RangeOutcome::V(4_611_686_018_427_387_910)),
        ("loopField", &[63], RangeOutcome::Trap),
        ("loopField", &[64], RangeOutcome::Trap),
        ("loopInvariant", &[10], RangeOutcome::V(70)),
        ("staleChain", &[3, 5], RangeOutcome::V(5)),
        ("staleChain", &[5, i64::MAX], RangeOutcome::Trap),
        ("staleChain", &[5, -9], RangeOutcome::V(-7)),
    ];
    range_check_cases("range_fields", &src, cases);
}

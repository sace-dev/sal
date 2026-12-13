//! Sound range-based trap elision in the LLVM IR backend.
//!
//! * A `for` loop with a bounded accumulator gets a guarded fast copy (`nsw` adds) next to the
//!   original checked copy, and huge runtime bounds (`Int::MAX`) still trap through the latter.
//! * `edit`-escaped locals, recursive return ranges, and `Div` / `Rem` guards stay sound.
//! * The `Zero` store of a `$br` branch temporary is skipped only when every path writes it.
//!
//! Every case runs natively (LLVM `-O3` / `-Oz`) and is pinned against the Cranelift JIT.

mod common;

use common::check_sal;
use common::range_cases::{RangeCase, RangeOutcome, range_check_cases, range_fast_copy, range_fn_ir};
use sal_mir::mir::{MirExprKind, MirModule, MirStmt, MirType, lower_module_to_mir};
use sal_native::llvm::emit_mir_llvm_ir;
use sal_native::{LlvmOptLevel, emit_module_llvm_ir};

const LOOP_RANGE_SAL: &str = "\
function bigSteps(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + 1000000000000000000\n  end\n  return acc\nend\n\
function mixSum(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + (i % 10) - 3\n  end\n  return acc\nend\n\
function branchSum(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + if i % 2 == 0\n      3\n    else\n      -5\n    end\n  end\n  return acc\nend\n\
function divSafe(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + 100 / (i % 5 + 1)\n  end\n  return acc\nend\n\
function bump(edit v: Int) returns Unit\n  v = v + 4611686018427387904\nend\n\
function escaped(k: Int) returns Int\n  var x = 1\n  bump(edit x)\n  return x * k\nend\n\
function rec(n: Int) returns Int\n  if n <= 0\n    return 1\n  end\n  return rec(n - 1) * 2\nend\n";

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
// @sace-calls range_fast_copy
#[test]
fn bounded_accumulators_get_guarded_fast_loops_and_huge_bounds_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(LOOP_RANGE_SAL), None).expect("emit LOOP_RANGE_SAL");
    let big = range_fn_ir(&ir, "bigSteps");
    assert!(big.contains("forfast") && big.contains("forchecked"), "bigSteps must be versioned:\n{big}");
    let guard = big.lines().find(|l| l.contains("icmp sle i64")).unwrap_or_else(|| panic!("no guard:\n{big}"));
    assert!(guard.ends_with(", 8"), "1e18 steps from 0 are safe for at most 8 iterations: `{guard}`\n{big}");
    assert!(range_fast_copy(big).contains("add nsw i64 %"), "fast copy must add without a trap:\n{big}");
    assert!(big.contains("@\"llvm.sadd.with.overflow.i64\""), "checked copy must keep the overflow trap:\n{big}");
    for name in ["bigSteps", "mixSum", "branchSum", "divSafe"] {
        let fast = range_fast_copy(range_fn_ir(&ir, name));
        assert!(!fast.contains("trap_label") && !fast.contains("with.overflow"), "{name} fast copy must be trap-free:\n{fast}");
    }
    let div = range_fn_ir(&ir, "divSafe");
    assert!(!div.contains("@.sal.trap(i32 2)"), "divisor in 1..=5 never traps:\n{div}");
    assert!(
        range_fn_ir(&ir, "escaped").contains("@\"llvm.smul.with.overflow.i64\""),
        "an `edit`-escaped local must not keep its pre-call range"
    );
    assert!(range_fn_ir(&ir, "rec").contains("@\"llvm.smul.with.overflow.i64\""), "recursive range must stay unknown");
    let cases: &[RangeCase] = &[
        ("bigSteps", &[8], RangeOutcome::V(8_000_000_000_000_000_000)),
        ("bigSteps", &[9], RangeOutcome::V(9_000_000_000_000_000_000)),
        ("bigSteps", &[10], RangeOutcome::Trap),
        ("bigSteps", &[i64::MAX], RangeOutcome::Trap),
        ("bigSteps", &[0], RangeOutcome::V(0)),
        ("bigSteps", &[-7], RangeOutcome::V(0)),
        ("mixSum", &[1000], RangeOutcome::V(1500)),
        ("mixSum", &[7], RangeOutcome::V(0)),
        ("branchSum", &[10], RangeOutcome::V(-10)),
        ("branchSum", &[1001], RangeOutcome::V(-997)),
        ("divSafe", &[5], RangeOutcome::V(228)),
        ("divSafe", &[10], RangeOutcome::V(456)),
        ("escaped", &[1], RangeOutcome::V(4_611_686_018_427_387_905)),
        ("escaped", &[2], RangeOutcome::Trap),
        ("escaped", &[-2], RangeOutcome::Trap),
        ("rec", &[10], RangeOutcome::V(1024)),
        ("rec", &[62], RangeOutcome::V(4_611_686_018_427_387_904)),
        ("rec", &[63], RangeOutcome::Trap),
    ];
    range_check_cases("range_loops", LOOP_RANGE_SAL, cases);
}

const BR_ZERO_SAL: &str = "\
choice Light\n  Red\n  Amber\n  Green(seconds: Int)\nend\n\
function pick(k: Int, s: Int) returns Int\n  let light = if k == 0\n    Red\n  else if k == 1\n    Amber\n  else\n    Green(seconds: s)\n  end\n\
  return match light\n    case Red\n      30\n    case Amber\n      5\n    case Green(seconds)\n      seconds * 2 + 1\n  end\nend\n\
function early(x: Int) returns Int\n  let y = if x > 0\n    x\n  else\n    return 100\n  end\n  return y + 1\nend\n";

/// Drop the `$br = ...` write from the `then` arm that follows the first aggregate `$br` temporary.
fn range_unassign_then_arm(mir: &mut MirModule, func: &str) -> bool {
    let Some(f) = mir.functions.iter_mut().find(|f| f.name == func) else { return false };
    let Some(idx) = f.body.iter().position(|s| {
        matches!(s, MirStmt::Let { name, ty: MirType::Choice(_), value } if name.starts_with("$br") && value.kind == MirExprKind::Zero)
    }) else {
        return false;
    };
    let MirStmt::Let { name, .. } = &f.body[idx] else { return false };
    let name = name.clone();
    let Some(MirStmt::If { then_body, .. }) = f.body.get_mut(idx + 1) else { return false };
    let before = then_body.len();
    then_body.retain(|s| !matches!(s, MirStmt::Assign { place, .. } if place.local == name));
    then_body.len() < before
}

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
#[test]
fn br_zero_store_is_skipped_only_when_every_path_writes_it() {
    let module = check_sal(BR_ZERO_SAL);
    let ir = emit_module_llvm_ir(&module, None).expect("emit BR_ZERO_SAL");
    let pick = range_fn_ir(&ir, "pick");
    assert!(!pick.contains("llvm.memset"), "definitely-assigned `$br` must not be zeroed:\n{pick}");
    let mut mir = lower_module_to_mir(&module, None).expect("lower BR_ZERO_SAL");
    assert!(range_unassign_then_arm(&mut mir, "pick"), "expected `let $br = Zero; if ...` in `pick`");
    let broken = emit_mir_llvm_ir(&mir, LlvmOptLevel::O3).expect("emit mutated MIR");
    assert!(
        range_fn_ir(&broken, "pick").contains("llvm.memset"),
        "a path that skips the write must keep the zeroing store:\n{broken}"
    );
    let cases: &[RangeCase] = &[
        ("pick", &[0, 9], RangeOutcome::V(30)),
        ("pick", &[1, 9], RangeOutcome::V(5)),
        ("pick", &[2, 20], RangeOutcome::V(41)),
        ("pick", &[2, i64::MAX], RangeOutcome::Trap),
        ("early", &[5], RangeOutcome::V(6)),
        ("early", &[-5], RangeOutcome::V(100)),
        ("early", &[i64::MAX], RangeOutcome::Trap),
    ];
    range_check_cases("range_br_zero", BR_ZERO_SAL, cases);
}

const REFINE_SAL: &str = "\
function holds(mask: UInt16, bit: UInt16) returns Bool\n  return bit < 16 and ((mask >> bit) & 1) == 1\nend\n\
function guarded(mask: UInt64, slot: UInt32) returns Int\n  if slot >= 64\n    return -1\n  else\n    return ((mask >> (slot as UInt64)) & 255) as Int\n  end\nend\n\
function eitherSide(x: Int, k: Int) returns Int\n  if k < 0 or k > 62\n    return 0\n  end\n  return x << k\nend\n\
function unguarded(mask: UInt16, bit: UInt16) returns Int\n  return (mask >> bit) as Int\nend\n\
function wrongSide(mask: UInt16, bit: UInt16) returns Int\n  if bit < 16\n    return 0\n  end\n  return (mask >> bit) as Int\nend\n\
function holdsI(mask: Int, bit: Int) returns Int\n  return if holds(mask as UInt16, bit as UInt16)\n    1\n  else\n    0\n  end\nend\n\
function guardedI(mask: Int, slot: Int) returns Int\n  return guarded(mask as UInt64, slot as UInt32)\nend\n\
function unguardedI(mask: Int, bit: Int) returns Int\n  return unguarded(mask as UInt16, bit as UInt16)\nend\n\
function wrongSideI(mask: Int, bit: Int) returns Int\n  return wrongSide(mask as UInt16, bit as UInt16)\nend\n";

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
#[test]
fn branch_conditions_refine_ranges_and_unguarded_shifts_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(REFINE_SAL), None).expect("emit REFINE_SAL");
    for name in ["holds", "guarded", "eitherSide"] {
        let f = range_fn_ir(&ir, name);
        assert!(!f.contains("trap_label"), "{name}: the guard proves the shift count:\n{f}");
    }
    for name in ["unguarded", "wrongSide"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i16") && f.contains("trap_label"), "{name} must keep its shift-count trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("holdsI", &[8, 3], RangeOutcome::V(1)),
        ("holdsI", &[8, 2], RangeOutcome::V(0)),
        ("holdsI", &[65_535, 16], RangeOutcome::V(0)),
        ("holdsI", &[65_535, 65_535], RangeOutcome::V(0)),
        ("guardedI", &[0x0f00, 8], RangeOutcome::V(15)),
        ("guardedI", &[i64::MAX, 62], RangeOutcome::V(1)),
        ("guardedI", &[i64::MAX, 63], RangeOutcome::V(0)),
        ("guardedI", &[0, 64], RangeOutcome::V(-1)),
        ("eitherSide", &[5, 3], RangeOutcome::V(40)),
        ("eitherSide", &[1, 62], RangeOutcome::V(1 << 62)),
        ("eitherSide", &[5, 63], RangeOutcome::V(0)),
        ("eitherSide", &[5, -1], RangeOutcome::V(0)),
        ("unguardedI", &[12, 2], RangeOutcome::V(3)),
        ("unguardedI", &[12, 16], RangeOutcome::Trap),
        ("wrongSideI", &[12, 2], RangeOutcome::V(0)),
        ("wrongSideI", &[12, 16], RangeOutcome::Trap),
    ];
    range_check_cases("range_refine", REFINE_SAL, cases);
}

const VIEW_LOOP_SAL: &str = "\
function total(s: Slice<Int>) returns Int\n  var acc = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function shifted(s: Slice<Int>) returns Int\n  var acc = 0\n  for i in 0..sliceLength(s)\n    acc = acc + sliceGet(s, i + 1)\n  end\n  return acc\nend\n\
function fromMinus(s: Slice<Int>, k: Int) returns Int\n  var acc = 0\n  for i in k..sliceLength(s)\n    acc = acc + sliceGet(s, i)\n  end\n  return acc\nend\n\
function totalDemo(k: Int) returns Int\n  let xs = [1, 2, 3, k]\n  return total(asSlice(xs))\nend\n\
function shiftedDemo(k: Int) returns Int\n  let xs = [1, 2, 3, k]\n  return shifted(asSlice(xs))\nend\n\
function fromMinusDemo(k: Int) returns Int\n  let xs = [1, 2, 3, 4]\n  return fromMinus(asSlice(xs), k)\nend\n";

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
#[test]
fn slice_length_loops_elide_only_proved_slice_bounds_checks() {
    let ir = emit_module_llvm_ir(&check_sal(VIEW_LOOP_SAL), None).expect("emit VIEW_LOOP_SAL");
    let total = range_fn_ir(&ir, "total");
    assert!(!total.contains("icmp uge"), "`for i in 0..sliceLength(s)` proves `sliceGet(s, i)`:\n{total}");
    for name in ["shifted", "fromMinus"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i64"), "{name} must keep its slice bounds trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("totalDemo", &[4], RangeOutcome::V(10)),
        ("totalDemo", &[i64::MAX], RangeOutcome::Trap),
        ("shiftedDemo", &[4], RangeOutcome::Trap),
        ("fromMinusDemo", &[0], RangeOutcome::V(10)),
        ("fromMinusDemo", &[2], RangeOutcome::V(7)),
        ("fromMinusDemo", &[-1], RangeOutcome::Trap),
    ];
    range_check_cases("range_view_loop", VIEW_LOOP_SAL, cases);
}

const ONCE_SAL: &str = "\
function once(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + i\n  end\n  return acc\nend\n\
function flat(x: Int) returns Int\n  return x * 3\nend\n\
function twice(n: Int) returns Int\n  var acc = 0\n  while acc < n\n    acc = acc + 2\n  end\n  return acc\nend\n\
function four(n: Int) returns Int\n  var acc = 1\n  while acc < n\n    acc = acc * 2\n  end\n  return acc\nend\n\
function five(n: Int) returns Int\n  var acc = 1\n  while acc < n\n    acc = acc * 3\n  end\n  return acc\nend\n\
function shared(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + i * i\n  end\n  return acc\nend\n\
function down(n: Int) returns Int\n  for i in 0..n\n    if i == 3\n      return root(n - 1)\n    end\n  end\n  return 0\nend\n\
function root(x: Int) returns Int\n  return once(x) + flat(x) + twice(x) + twice(x + 1) + down(x) + shared(x) + four(x) + four(x + 1) + five(x) + five(x + 1) + five(x + 2)\nend\n\
function other(x: Int) returns Int\n  return shared(x + 2) + four(x) + four(x + 3) + five(x) + five(x + 4)\nend\n";

#[test]
fn few_call_site_loop_helpers_are_always_inlined_at_o3() {
    let module = check_sal(ONCE_SAL);
    let entries = Some(&["root", "other"][..]);
    let ir = emit_module_llvm_ir(&module, entries).expect("emit ONCE_SAL");
    let head = |name: &str| range_fn_ir(&ir, name).lines().next().unwrap_or_default().to_string();
    // One site, two sites in one caller, one site in each of two exports (the multi-export
    // cliff), and four sites (`extendCone`'s count) are all force-inlined.
    for name in ["once", "twice", "shared", "four", "flat"] {
        assert!(head(name).contains("internal") && head(name).contains("alwaysinline"), "{name}:\n{ir}");
    }
    for name in ["five", "down", "root", "other"] {
        assert!(!head(name).contains("alwaysinline"), "{name}: five call sites, recursion, or an entry:\n{ir}");
    }
    let mir = lower_module_to_mir(&module, entries).expect("lower ONCE_SAL");
    let oz = sal_native::llvm::emit_mir_llvm_ir_for_entries(&mir, LlvmOptLevel::Oz, entries).expect("emit -Oz");
    let oz_head = |name: &str| range_fn_ir(&oz, name).lines().next().unwrap_or_default().to_string();
    // `--size` force-inlines only tiny loop-free helpers, whose call sequence (by-pointer
    // aggregates, a call, a reload) outweighs their body; loops stay out of line.
    assert!(oz_head("flat").contains("alwaysinline"), "tiny accessor inlined at -Oz:\n{oz}");
    for name in ["once", "twice", "shared", "four", "five", "down", "root", "other"] {
        assert!(!oz_head(name).contains("alwaysinline"), "{name}: a loop, recursion, or an entry at -Oz:\n{oz}");
    }
    let all = emit_module_llvm_ir(&module, None).expect("emit");
    for name in ["once", "flat"] {
        assert!(range_fn_ir(&all, &format!(".sal.body.{name}")).lines().next().is_some_and(|l| l.contains("alwaysinline")));
        let symbol = format!("@\"{name}\"(");
        assert!(all.lines().any(|l| l.starts_with("define i64 ") && l.contains(&symbol) && !l.contains("alwaysinline")));
    }
}

const MASK_SAL: &str = "\
function table() returns Array<Int, 32>\n  var t = [0; 32]\n  for i in 0..32\n    arraySet(edit t, i, i * 3)\n  end\n  return t\nend\n\
function maskGet(x: Int) returns Int\n  return arrayGet(table(), x & 31)\nend\n\
function orGet(x: Int) returns Int\n  return arrayGet(table(), (x & 15) | 16)\nend\n\
function xorGet(x: Int) returns Int\n  return arrayGet(table(), (x & 15) ^ ((x >> 4) & 16))\nend\n\
function shrGet(x: Int) returns Int\n  return arrayGet(table(), (x & 0x7FFFFFFFFFFFFFFF) >> 58)\nend\n\
function signedShr(x: Int) returns Int\n  return arrayGet(table(), (x >> 59) + 16)\nend\n\
function remMasked(x: Int) returns Int\n  return arrayGet(table(), (x & 1023) % 32)\nend\n\
function remAny(x: Int) returns Int\n  return arrayGet(table(), x % 32)\nend\n\
function bitTooHigh(x: Int) returns Int\n  return arrayGet(table(), x & 32)\nend\n\
function orTooHigh(x: Int) returns Int\n  return arrayGet(table(), (x & 31) | 32)\nend\n";

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
#[test]
fn masks_shifts_and_remainders_bound_indices_but_out_of_range_masks_still_trap() {
    let ir = emit_module_llvm_ir(&check_sal(MASK_SAL), None).expect("emit MASK_SAL");
    for name in ["maskGet", "orGet", "xorGet", "shrGet", "signedShr", "remMasked"] {
        let f = range_fn_ir(&ir, name);
        assert!(!f.contains("icmp uge"), "{name}: the index range is inside 0..32:\n{f}");
    }
    // `x % 32` may be negative, `x & 32` may be 32 and `| 32` always is: the trap stays.
    for name in ["remAny", "bitTooHigh", "orTooHigh"] {
        let f = range_fn_ir(&ir, name);
        assert!(f.contains("icmp uge i64"), "{name} must keep its bounds trap:\n{f}");
    }
    let cases: &[RangeCase] = &[
        ("maskGet", &[-1], RangeOutcome::V(93)),
        ("orGet", &[0], RangeOutcome::V(48)),
        ("xorGet", &[0x1F], RangeOutcome::V(45)),
        ("xorGet", &[-1], RangeOutcome::V(93)),
        ("shrGet", &[-1], RangeOutcome::V(93)),
        ("signedShr", &[i64::MIN], RangeOutcome::V(0)),
        ("signedShr", &[i64::MAX], RangeOutcome::V(93)),
        ("remMasked", &[1000], RangeOutcome::V(24)),
        ("remAny", &[33], RangeOutcome::V(3)),
        ("remAny", &[-1], RangeOutcome::Trap),
        ("bitTooHigh", &[31], RangeOutcome::V(0)),
        ("bitTooHigh", &[32], RangeOutcome::Trap),
        ("orTooHigh", &[0], RangeOutcome::Trap),
    ];
    range_check_cases("range_masks", MASK_SAL, cases);
}

const AFFINE_SAL: &str = "\
choice Dir\n  North\n  East\n  South\n  West\nend\n\
function pick(k: Int) returns Dir\n  if k == 0\n    return North\n  else if k == 1\n    return East\n  else if k == 2\n    return South\n  end\n  return West\nend\n\
function encode(d: Dir) returns Int\n  return match d\n    case North\n      10\n    case East\n      13\n    case South\n      16\n    case West\n      19\n  end\nend\n\
function encodeBad(d: Dir) returns Int\n  return match d\n    case North\n      0\n    case East\n      1\n    case South\n      5\n    case West\n      2\n  end\nend\n\
function encodeI(k: Int) returns Int\n  return encode(pick(k))\nend\n\
function encodeBadI(k: Int) returns Int\n  return encodeBad(pick(k))\nend\n";

// @sace-calls range_check_cases
// @sace-calls range_fn_ir
#[test]
fn affine_enum_encodings_lower_to_arithmetic() {
    let ir = emit_module_llvm_ir(&check_sal(AFFINE_SAL), None).expect("emit AFFINE_SAL");
    let encode = range_fn_ir(&ir, "encode");
    assert!(!encode.contains("switch") && encode.contains("mul i64"), "10 + 3 * tag needs no switch:\n{encode}");
    assert!(range_fn_ir(&ir, "encodeBad").contains("switch"), "a non-affine encoding keeps its switch:\n{ir}");
    let cases: &[RangeCase] = &[
        ("encodeI", &[0], RangeOutcome::V(10)),
        ("encodeI", &[1], RangeOutcome::V(13)),
        ("encodeI", &[2], RangeOutcome::V(16)),
        ("encodeI", &[3], RangeOutcome::V(19)),
        ("encodeBadI", &[0], RangeOutcome::V(0)),
        ("encodeBadI", &[2], RangeOutcome::V(5)),
        ("encodeBadI", &[9], RangeOutcome::V(2)),
    ];
    range_check_cases("range_affine", AFFINE_SAL, cases);
}

mod common;

use common::{TempDir, check_sal, compile_and_link_aot, run_aot_case};
use sal_native::aot::build_runtime_staticlib;

const DECIMAL_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
function decExactAdd() returns Bool\ndo\n\
  let a: Decimal = 0.1\n  let b: Decimal = 0.2\n  let negLit: Decimal = -0.3\n\
  let sum: Decimal = a + b\n  let negVar: Decimal = -sum\n\
  return sum == 0.3 and 0.3 == sum and (sum + negLit) == 0.0 and negVar == negLit and a < b and a <= b and b > a and b >= a and a != b\nend\n\
function decBuiltinEq() returns Bool do return decimalFromInt(1) == decimalFromInt(1) end\n\
function decBuiltinsCheck() returns Int\ndo\n\
  let a = decimalFromScaled(10, 1)\n  let b = decimalFromScaled(100, 2)\n\
  let c = decimalAdd(a, decimalFromInt(2))\n  let d = decimalSub(c, decimalFromScaled(5, 1))\n\
  let p = decimalMul(d, decimalFromInt(4))\n\
  if decimalEquals(a, b) and decimalLessThan(a, c) and decimalScale(p) == 0\n    return decimalMantissa(p)\n  end\n  return -1\nend\n\
function u64DecRoundtrip(x: UInt64) returns UInt64\ndo\n  let d: Decimal = x as Decimal\n  return d as UInt64\nend\n\
function u64DecPositive(x: UInt64) returns Bool\ndo\n  let d: Decimal = x as Decimal\n  return d > 0.0\nend\n\
function decCastRoundtrips() returns Int\ndo\n\
  let a: Decimal = (127 as Int8) as Decimal\n  let b: Decimal = (255 as UInt8) as Decimal\n\
  let f64v: Float = (1.5 as Decimal) as Float\n  let f32v: Float32 = (2.5 as Decimal) as Float32\n\
  let sum = a + b + (f64v as Decimal) + (f32v as Decimal)\n\
  let i8v: Int8 = (127.0 as Decimal) as Int8\n  let u8v: UInt8 = (255.0 as Decimal) as UInt8\n\
  return (sum as Int) + (i8v as Int) + (u8v as Int)\nend\n\
function makeDecHelper() returns Decimal\ndo\n  let x: Decimal = 0.1\n  let y: Decimal = 0.2\n  return x + y\nend\n\
function decLoopNoLeak() returns Int\ndo\n\
  let mut i = 0\n  let mut total = 0\n  while i < 15\n    let d = makeDecHelper()\n    total = total + decimalMantissa(d)\n    i = i + 1\n  end\n  return total\nend\n\
function trapDecMulOverflow() returns Int\ndo\n  let a: Decimal = 1000000000000000\n  let b: Decimal = a * a\n  return b as Int\nend\n\
function trapDecToI8Hi() returns Int do let d: Decimal = 300.0\n  return (d as Int8) as Int end\n\
function trapDecToI8Lo() returns Int do let d: Decimal = -129.0\n  return (d as Int8) as Int end\n\
function trapDecToU8Hi() returns Int do let d: Decimal = 256.0\n  return (d as UInt8) as Int end\n\
function trapFloatToI8() returns Int do let f: Float = 300.0\n  return (f as Int8) as Int end\n\
function trapDecNegToU64() returns UInt64 do let d: Decimal = -1.0\n  return d as UInt64 end\n\
function trapFloatNegToU64() returns UInt64 do let f: Float = -1.0\n  return f as UInt64 end\n\
function trapFloatInfToDec() returns Int do let f: Float = (1 as Float) / (0 as Float)\n  return (f as Decimal) as Int end\n\
function trapFloatNanToDec() returns Int do let f: Float = (0 as Float) / (0 as Float)\n  return (f as Decimal) as Int end\n";

const DECIMAL_C_MAIN: &str = r#"
#include <signal.h>
#include <stdint.h>
#include <stdlib.h>
static void on_trap(int sig) { _Exit(128 + sig); }
static void install_trap_handler(void) {
    signal(SIGILL, on_trap); signal(SIGABRT, on_trap); signal(SIGFPE, on_trap);
#ifdef SIGTRAP
    signal(SIGTRAP, on_trap);
#endif
}
extern int64_t sal_rt_live_allocations(void);
extern int64_t decExactAdd(void), decBuiltinEq(void), decBuiltinsCheck(void);
extern uint64_t u64DecRoundtrip(uint64_t);
extern int64_t u64DecPositive(uint64_t), decCastRoundtrips(void), decLoopNoLeak(void);
extern int64_t trapDecMulOverflow(void), trapDecToI8Hi(void), trapDecToI8Lo(void);
extern int64_t trapDecToU8Hi(void), trapFloatToI8(void), trapFloatInfToDec(void), trapFloatNanToDec(void);
extern uint64_t trapDecNegToU64(void), trapFloatNegToU64(void);
int main(int argc, char **argv) {
    install_trap_handler();
    int mode = argc > 1 ? atoi(argv[1]) : 0;
    if (mode == 0) {
        if (decExactAdd() != 1 || sal_rt_live_allocations() != 0) return 1;
        if (decBuiltinEq() != 1 || sal_rt_live_allocations() != 0) return 2;
        if (decBuiltinsCheck() != 10 || sal_rt_live_allocations() != 0) return 3;
        uint64_t big = (1ULL << 63);
        if (u64DecRoundtrip(big) != big || u64DecRoundtrip(big + 5ULL) != big + 5ULL) return 4;
        if (u64DecPositive(big) != 1 || sal_rt_live_allocations() != 0) return 5;
        if (decCastRoundtrips() != 768 || sal_rt_live_allocations() != 0) return 6;
        if (decLoopNoLeak() != 45 || sal_rt_live_allocations() != 0) return 7;
        return 0;
    }
    if (mode == 1) return (int)trapDecMulOverflow();
    if (mode == 2) return (int)trapDecToI8Hi();
    if (mode == 3) return (int)trapDecToI8Lo();
    if (mode == 4) return (int)trapDecToU8Hi();
    if (mode == 5) return (int)trapFloatToI8();
    if (mode == 6) return (int)trapDecNegToU64();
    if (mode == 7) return (int)trapFloatNegToU64();
    if (mode == 8) return (int)trapFloatInfToDec();
    if (mode == 9) return (int)trapFloatNanToDec();
    return 99;
}
"#;

const NESTED_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
record C\n  b: B\n  z: Int\nend\n\
record B\n  a: A\n  w: Int\nend\n\
record A\n  v: Int\nend\n\
choice Box\n  WrapB(inner: B, bonus: Int)\n  EmptyBox\nend\n\
choice OuterBox\n  NestedBox(child: Box)\n  NoOuter\nend\n\
record Holder\n  boxed: Box\n  tag: Int\nend\n\
function makeC(v: Int, w: Int, z: Int) returns C do return C(b: B(a: A(v: v), w: w), z: z) end\n\
function bumpA(edit a: A, delta: Int) returns Unit do a.v = a.v + delta end\n\
function swapA(x: A) returns A do return A(v: x.v + 5) end\n\
function setBox(edit bx: Box, v: Int) returns Unit\ndo\n  bx = WrapB(inner: B(a: A(v: v), w: v + 1), bonus: 3)\nend\n\
function testNestedRecords() returns Int\ndo\n\
  let mut c = makeC(1, 2, 3)\n  let r0 = c.b.a.v\n  let r1 = makeC(4, 5, 6).b.a.v\n  c.b.a.v = 99\n\
  bumpA(edit c.b.a, 1)\n  c.b = B(a: c.b.a, w: c.b.a.v + 7)\n  c.b.a = swapA(c.b.a)\n\
  let mut b2 = B(a: A(v: 10), w: 20)\n  b2 = B(a: A(v: b2.w), w: b2.a.v)\n\
  return r0 * 100000 + r1 * 10000 + c.b.a.v * 100 + c.b.w + b2.a.v + b2.w + c.z\nend\n\
function testNestedChoices() returns Int\ndo\n\
  let mut h = Holder(boxed: WrapB(inner: B(a: A(v: 7), w: 8), bonus: 9), tag: 2)\n  let mut acc = 0\n\
  match h.boxed\n    case WrapB(b, bonus)\n      h.boxed = EmptyBox\n      acc = b.a.v * 100 + b.w * 10 + bonus\n    case EmptyBox\n      acc = -1\n  end\n\
  setBox(edit h.boxed, 30)\n  let outer = NestedBox(child: h.boxed)\n\
  match outer\n    case NestedBox(ch)\n      match ch\n        case WrapB(b2, bonus2)\n          acc = acc + b2.a.v + b2.w + bonus2\n        case EmptyBox\n          acc = -2\n      end\n    case NoOuter\n      acc = -3\n  end\n  return acc + h.tag\nend\n";

const NESTED_DEC_SAL: &str = "\
record Price\n  amt: Decimal\nend\n\
record LineItem\n  price: Price\n  qty: Int\nend\n\
choice OrderSlot\n  ItemSlot(item: LineItem)\n  NoItem\nend\n\
function makeOrderSlot() returns OrderSlot\ndo\n  let base: Decimal = 1.25\n  let tax: Decimal = 0.25\n  return ItemSlot(item: LineItem(price: Price(amt: base + tax), qty: 4))\nend\n\
function bumpPrice(edit p: Price) returns Unit\ndo\n  let delta = (0.25 as Decimal) + (0.25 as Decimal)\n  p.amt = p.amt + delta\nend\n\
function testNestedDecimalAggregates() returns Int\ndo\n\
  let mut i = 0\n  let mut total = 0\n  let mut peak = 0\n  while i < 10\n\
    let slot = makeOrderSlot()\n\
    match slot\n      case ItemSlot(li)\n        let mut copy = li\n        bumpPrice(edit copy.price)\n        let lineTotal = copy.price.amt * (copy.qty as Decimal)\n        total = total + (lineTotal as Int)\n      case NoItem\n        total = -999\n    end\n\
    let live = sal_rt_live_allocations()\n    if live > peak\n      peak = live\n    end\n    i = i + 1\n  end\n\
  if peak > 40\n    return -peak\n  end\n  return total\nend\n";

const NESTED_C_MAIN: &str = r#"
#include <stdint.h>
extern int64_t sal_rt_live_allocations(void);
extern int64_t testNestedRecords(void), testNestedChoices(void), testNestedDecimalAggregates(void);
int main(void) {
    if (testNestedRecords() != 150640) return 1;
    if (testNestedChoices() != 855) return 2;
    if (testNestedDecimalAggregates() != 80) return 3;
    if (sal_rt_live_allocations() != 0) return 4;
    return 0;
}
"#;

const SCALAR_EDIT_C_MAIN: &str = r#"
#include <stdint.h>
extern int64_t sal_rt_live_allocations(void);
extern int64_t inc(int64_t *x);
extern int64_t valueSemanticsCheck(void), scalarEditTypesCheck(void), decimalEditCheck(void);
int main(void) {
    int64_t direct = 41;
    inc(&direct);
    if (direct != 42) return 1;
    if (scalarEditTypesCheck() != 470) return 2;
    if (decimalEditCheck() != 35) return 3;
    if (sal_rt_live_allocations() != 0) return 4;
    if (valueSemanticsCheck() != 162) return 5;
    if (sal_rt_live_allocations() != 0) return 6;
    return 0;
}
"#;

#[test]
fn aot_decimal_exactness_builtins_casts_traps_and_zero_leaks() {
    let (_dir, exe) = compile_and_link_aot(&check_sal(DECIMAL_SAL), DECIMAL_C_MAIN, "decimal", None);
    let ok = run_aot_case(&exe, "0");
    assert!(
        ok.status.success(),
        "AOT decimal exactness/leak check failed ({}): {}",
        ok.status,
        String::from_utf8_lossy(&ok.stderr)
    );
    for (mode, label) in [
        ("1", "Decimal mul overflow"),
        ("2", "Decimal 300.0 as Int8"),
        ("3", "Decimal -129.0 as Int8"),
        ("4", "Decimal 256.0 as UInt8"),
        ("5", "Float 300.0 as Int8"),
        ("6", "Decimal -1.0 as UInt64"),
        ("7", "Float -1.0 as UInt64"),
        ("8", "Float Inf as Decimal"),
        ("9", "Float NaN as Decimal"),
    ] {
        let out = run_aot_case(&exe, mode);
        assert!(
            !out.status.success(),
            "expected non-zero trap exit for {label} (mode {mode}), got success"
        );
    }
}

#[test]
fn aot_nested_records_choices_mutations_and_decimal_aggregates() {
    let rt_dir = TempDir::new("rt_cache");
    let rt_archive = rt_dir.path().join("libsal_rt.a");
    let flags = build_runtime_staticlib(&rt_archive).expect("build runtime staticlib");
    let nested_src = format!("{NESTED_SAL}\n{NESTED_DEC_SAL}");
    let (_dir, exe) = compile_and_link_aot(
        &check_sal(&nested_src),
        NESTED_C_MAIN,
        "nested",
        Some((&rt_archive, &flags)),
    );
    let out = run_aot_case(&exe, "0");
    assert!(
        out.status.success(),
        "AOT nested records/choices/decimal check failed ({}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn aot_scalar_edit_params_and_value_semantics() {
    let (_dir, exe) = compile_and_link_aot(&check_sal(common::fixtures::SCALAR_EDIT_SAL), SCALAR_EDIT_C_MAIN, "scalar_edit", None);
    let out = run_aot_case(&exe, "0");
    assert!(
        out.status.success(),
        "AOT scalar edit check failed ({}): {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
}

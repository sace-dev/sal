pub const CLUSTER2_SAL: &str = r#"
record Money
  amt: Decimal
end
function decId(x: Decimal) returns Decimal do return x end
function decMoneyExact() returns Bool
do
  let a: Decimal = 0.1
  let b: Decimal = 0.2
  let m = Money(amt: 1.5)
  let f0: Float = 2.5
  let f: Decimal = f0 as Decimal
  return decId(a + b) == 0.3 and decimalFromInt(1) == decimalFromInt(1) and (m.amt + f) == 4.0
end
function u64DecRoundtrip(x: UInt64) returns UInt64
do
  let d: Decimal = x as Decimal
  return d as UInt64
end
function u64DecPositive(x: UInt64) returns UInt64
do
  let d: Decimal = x as Decimal
  if d > 0.0
    return 1
  else
    return 0
  end
end
function decToI8(x: Int) returns Int
do
  let d: Decimal = x as Decimal
  return (d as Int8) as Int
end
function decToU8(x: Int) returns Int
do
  let d: Decimal = x as Decimal
  return (d as UInt8) as Int
end
function decNegToU64() returns UInt64
do
  let d: Decimal = -1.0
  return d as UInt64
end
function decMulOverflow() returns Int
do
  let a: Decimal = 1000000000000000000
  let b: Decimal = a * a
  return b as Int
end
function floatDivToDec(a: Int, b: Int) returns Int
do
  let f: Float = (a as Float) / (b as Float)
  let d: Decimal = f as Decimal
  return d as Int
end
"#;

pub const CLUSTER2_C_MAIN: &str = r#"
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
extern int64_t decMoneyExact(void);
extern uint64_t u64DecRoundtrip(uint64_t);
extern uint64_t u64DecPositive(uint64_t);
extern int64_t decToI8(int64_t);
extern int64_t decToU8(int64_t);
extern uint64_t decNegToU64(void);
extern int64_t decMulOverflow(void);
extern int64_t floatDivToDec(int64_t, int64_t);
int main(int argc, char **argv) {
    install_trap_handler();
    int c = argc > 1 ? atoi(argv[1]) : 0;
    volatile uint64_t sink = 0;
    switch (c) {
        case 0: {
            uint64_t big = (1ULL << 63) + 5ULL;
            if (decMoneyExact() != 1 || sal_rt_live_allocations() != 0) return 1;
            if (u64DecRoundtrip(big) != big || u64DecPositive(big) != 1) return 2;
            if (decToI8(127) != 127 || decToU8(255) != 255 || decToI8(42) != 42) return 3;
            if (sal_rt_live_allocations() != 0) return 4;
            return 0;
        }
        case 1: sink = (uint64_t)decToI8(300); break;
        case 2: sink = (uint64_t)decToI8(-129); break;
        case 3: sink = (uint64_t)decToU8(-1); break;
        case 4: sink = (uint64_t)decToU8(256); break;
        case 5: sink = decNegToU64(); break;
        case 6: sink = (uint64_t)decMulOverflow(); break;
        case 7: sink = (uint64_t)floatDivToDec(1, 0); break;
        case 8: sink = (uint64_t)floatDivToDec(0, 0); break;
    }
    return sink == 999999 ? 0 : 0;
}
"#;

pub const DECIMAL_CLEANUP_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int
record Money
  amt: Decimal
end
choice MaybeDec
  SomeDec(val: Decimal)
  NoDec
end
function sumCheck() returns Bool
do
  return (0.1 as Decimal) + 0.2 == 0.3
end
function builtinMantissa() returns Int
do
  let a = decimalFromInt(1)
  let b = decimalAdd(a, a)
  return decimalMantissa(b)
end
function makeDec() returns Decimal
do
  let x: Decimal = 0.1
  let y: Decimal = 0.2
  return x + y
end
function callMakeDec() returns Int
do
  let d = makeDec()
  return decimalMantissa(d)
end
function makeMoney() returns Money
do
  let t1: Decimal = 1.5
  let t2: Decimal = 2.5
  let t3 = (t1 + t2) - (0.5 as Decimal)
  return Money(amt: t3 + (0.5 as Decimal))
end
function bumpMoney(edit m: Money) returns Unit
do
  let delta = (0.25 as Decimal) + (0.25 as Decimal)
  m.amt = m.amt + delta
end
function makeSomeDec() returns MaybeDec
do
  let x = (0.1 as Decimal) + (0.2 as Decimal)
  return SomeDec(val: x + (0.2 as Decimal))
end
function loopAggregates() returns Int
do
  var i = 0
  var peak = 0
  while i < 10
    var m = makeMoney()
    bumpMoney(edit m)
    let c = makeSomeDec()
    let live = sal_rt_live_allocations()
    if live > peak
      peak = live
    end
    i = i + 1
  end
  return peak
end
function useAggregates() returns Int
do
  var m = makeMoney()
  bumpMoney(edit m)
  let c = makeSomeDec()
  match c
    case SomeDec(v)
      return (m.amt + v) as Int
    case NoDec
      return 0
  end
  return -1
end
function decTrap() returns Int
do
  let a: Decimal = 1000000000000000
  return (a * a) as Int
end
"#;

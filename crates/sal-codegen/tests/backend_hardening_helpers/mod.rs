pub mod cluster2;

pub const CLUSTER1_SAL: &str = r#"
function u8Add(a: UInt8, b: UInt8) returns UInt8 do return a + b end
function u8Sub(a: UInt8, b: UInt8) returns UInt8 do return a - b end
function u8Mul(a: UInt8, b: UInt8) returns UInt8 do return a * b end
function i8Add(a: Int8, b: Int8) returns Int8 do return a + b end
function i8Sub(a: Int8, b: Int8) returns Int8 do return a - b end
function i8Div(a: Int8, b: Int8) returns Int8 do return a / b end
function i8Rem(a: Int8, b: Int8) returns Int8 do return a % b end
function i8Neg(a: Int8) returns Int8 do return -a end
function i16Add(a: Int16, b: Int16) returns Int16 do return a + b end
function u16Sub(a: UInt16, b: UInt16) returns UInt16 do return a - b end
function i32Mul(a: Int32, b: Int32) returns Int32 do return a * b end
function u32Add(a: UInt32, b: UInt32) returns UInt32 do return a + b end
function i64Add(a: Int, b: Int) returns Int do return a + b end
function i64Sub(a: Int, b: Int) returns Int do return a - b end
function i64Mul(a: Int, b: Int) returns Int do return a * b end
function i64Div(a: Int, b: Int) returns Int do return a / b end
function i64Rem(a: Int, b: Int) returns Int do return a % b end
function i64Neg(a: Int) returns Int do return -a end
function u64Add(a: UInt64, b: UInt64) returns UInt64 do return a + b end
function u64Sub(a: UInt64, b: UInt64) returns UInt64 do return a - b end
function u64Mul(a: UInt64, b: UInt64) returns UInt64 do return a * b end
function u64Div(a: UInt64, b: UInt64) returns UInt64 do return a / b end
function u64Rem(a: UInt64, b: UInt64) returns UInt64 do return a % b end
function castI16ToI8(x: Int) returns Int do return ((x as Int16) as Int8) as Int end
function castI8ToU8(x: Int) returns Int do return ((x as Int8) as UInt8) as Int end
function castU8ToI8(x: Int) returns Int do return ((x as UInt8) as Int8) as Int end
function castI64ToU64(x: Int) returns Int do return (x as UInt64) as Int end
function castU64ToI64(x: UInt64) returns UInt64 do return (x as Int) as UInt64 end
function castU64ToU8(x: UInt64) returns UInt64 do return (x as UInt8) as UInt64 end
function castU8ToU16(x: Int) returns Int do return ((x as UInt8) as UInt16) as Int end
"#;

pub const CLUSTER1_C_MAIN: &str = r#"
#include <limits.h>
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
extern uint8_t u8Add(uint8_t, uint8_t); extern uint8_t u8Sub(uint8_t, uint8_t); extern uint8_t u8Mul(uint8_t, uint8_t);
extern int8_t i8Add(int8_t, int8_t); extern int8_t i8Div(int8_t, int8_t); extern int8_t i8Rem(int8_t, int8_t); extern int8_t i8Neg(int8_t);
extern int64_t i64Add(int64_t, int64_t); extern int64_t i64Mul(int64_t, int64_t); extern int64_t i64Div(int64_t, int64_t); extern int64_t i64Rem(int64_t, int64_t); extern int64_t i64Neg(int64_t);
extern uint64_t u64Add(uint64_t, uint64_t); extern uint64_t u64Mul(uint64_t, uint64_t);
extern int64_t castI16ToI8(int64_t); extern int64_t castI8ToU8(int64_t); extern int64_t castU8ToI8(int64_t);
extern int64_t castI64ToU64(int64_t); extern uint64_t castU64ToI64(uint64_t); extern uint64_t castU64ToU8(uint64_t); extern int64_t castU8ToU16(int64_t);
int main(int argc, char **argv) {
    install_trap_handler();
    int c = argc > 1 ? atoi(argv[1]) : 0;
    volatile uint64_t sink = 0;
    switch (c) {
        case 0:
            if (u8Add(200, 55) != 255 || i8Div(-128, 2) != -64) return 1;
            if (i64Mul(-2, 1LL << 62) != INT64_MIN) return 2;
            if (castI16ToI8(-128) != -128 || castI16ToI8(127) != 127 || castU8ToU16(255) != 255) return 3;
            return 0;
        case 1: sink = u8Add(255, 1); break;
        case 2: sink = u8Sub(0, 1); break;
        case 3: sink = u8Mul(20, 20); break;
        case 4: sink = (uint64_t)i8Add(127, 1); break;
        case 5: sink = (uint64_t)i8Div(-128, -1); break;
        case 6: sink = (uint64_t)i8Rem(-128, -1); break;
        case 7: sink = (uint64_t)i8Neg(-128); break;
        case 8: sink = (uint64_t)i64Add(INT64_MAX, 1); break;
        case 9: sink = (uint64_t)i64Mul(INT64_MAX, 2); break;
        case 10: sink = (uint64_t)i64Div(INT64_MIN, -1); break;
        case 11: sink = (uint64_t)i64Rem(INT64_MIN, -1); break;
        case 12: sink = (uint64_t)i64Div(10, 0); break;
        case 13: sink = (uint64_t)i64Rem(10, 0); break;
        case 14: sink = (uint64_t)i64Neg(INT64_MIN); break;
        case 15: sink = u64Add(UINT64_MAX, 1); break;
        case 16: sink = u64Mul(UINT64_MAX, 2); break;
        case 17: sink = (uint64_t)castI16ToI8(128); break;
        case 18: sink = (uint64_t)castI16ToI8(-129); break;
        case 19: sink = (uint64_t)castI8ToU8(-1); break;
        case 20: sink = (uint64_t)castU8ToI8(128); break;
        case 21: sink = (uint64_t)castI64ToU64(-1); break;
        case 22: sink = castU64ToI64(1ULL << 63); break;
        case 23: sink = castU64ToU8(300); break;
    }
    return sink == 999999 ? 0 : 0;
}
"#;

pub const CLUSTER3_SAL: &str = r#"
record BoxU8
  value: UInt8
end
function litF64ToInt() returns Int do return 1.5 as Int end
function litNegF64ToInt() returns Int do return -1.5 as Int end
function litIntToF32() returns Float32 do return 1 as Float32 end
function litIntToF32Math() returns Int
do
  let f: Float32 = 1 as Float32
  return (f + 2.5) as Int
end
function divF64ToInt(a: Int, b: Int) returns Int do return ((a as Float) / (b as Float)) as Int end
function divF64ToI8(a: Int, b: Int) returns Int do return (((a as Float) / (b as Float)) as Int8) as Int end
function divF64ToU8(a: Int, b: Int) returns Int do return (((a as Float) / (b as Float)) as UInt8) as Int end
function divF32ToI8(a: Int, b: Int) returns Int do return (((a as Float32) / (b as Float32)) as Int8) as Int end
function divF32ToU8(a: Int, b: Int) returns Int do return (((a as Float32) / (b as Float32)) as UInt8) as Int end
function cmpBoxU8(x: Int) returns Int
do
  let b = BoxU8(value: x as UInt8)
  if 1 < b.value and b.value > 1
    return 1
  end
  return 0
end
"#;

pub const CLUSTER3_C_MAIN: &str = r#"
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
extern int64_t litF64ToInt(void); extern int64_t litNegF64ToInt(void);
extern float litIntToF32(void); extern int64_t litIntToF32Math(void);
extern int64_t divF64ToInt(int64_t, int64_t); extern int64_t divF64ToI8(int64_t, int64_t);
extern int64_t divF64ToU8(int64_t, int64_t); extern int64_t divF32ToI8(int64_t, int64_t);
extern int64_t divF32ToU8(int64_t, int64_t); extern int64_t cmpBoxU8(int64_t);
int main(int argc, char **argv) {
    install_trap_handler();
    int c = argc > 1 ? atoi(argv[1]) : 0;
    volatile int64_t sink = 0;
    switch (c) {
        case 0:
            if (litF64ToInt() != 1 || litNegF64ToInt() != -1 || litIntToF32() != 1.0f || litIntToF32Math() != 3) return 1;
            if (divF64ToI8(1279, 10) != 127 || divF64ToI8(-1289, 10) != -128 || divF64ToU8(2559, 10) != 255) return 2;
            if (cmpBoxU8(0) != 0 || cmpBoxU8(1) != 0 || cmpBoxU8(200) != 1) return 3;
            return 0;
        case 1: sink = divF64ToInt(1, 0); break;
        case 2: sink = divF64ToInt(-1, 0); break;
        case 3: sink = divF64ToInt(0, 0); break;
        case 4: sink = divF64ToI8(128, 1); break;
        case 5: sink = divF64ToI8(-129, 1); break;
        case 6: sink = divF64ToU8(-1, 1); break;
        case 7: sink = divF64ToU8(256, 1); break;
        case 8: sink = divF32ToI8(128, 1); break;
        case 9: sink = divF32ToU8(256, 1); break;
        case 10: sink = divF32ToU8(1, 0); break;
    }
    return sink == 999999 ? 0 : 0;
}
"#;

pub const CLUSTER4_SAL: &str = r#"
record Pair
  a: Int
  b: Int
end
choice Val
  Empty
  Left(x: Int)
  Right(x: Int)
  Two(a: Int, b: Int)
end
function swap(p: Pair) returns Pair do return Pair(a: p.b, b: p.a) end
function flip(v: Val) returns Val
do
  match v
    case Left(x)
      return Right(x + 1)
    case Right(x)
      return Left(x * 2)
    case Two(a, b)
      return Two(b, a)
    case Empty
      return Empty
  end
  return Empty
end
function shortCircuitAndScoping(b: Int) returns Int
do
  var score = 0
  if b != 0 and 10 / b > 1
    score = score + 100
  end
  if b == 0 or 10 / b > 1
    score = score + 10
  end
  let x = 7
  if true
    let x = 99
    score = score + x
  end
  var i = 0
  while i < 2
    let x = 50
    score = score + x
    i = i + 1
  end
  return score + x
end
function recordsChoicesMatch() returns Int
do
  var p = Pair(a: 11, b: 29)
  p = Pair(a: p.b, b: p.a)
  p = swap(p)
  let q = swap(p)
  var c = Left(5)
  c = flip(c)
  c = flip(c)
  var pairC = Two(3, 8)
  pairC = flip(pairC)
  let outer = 3
  var acc = 0
  match c
    case Left(v)
      let outer = v * 10
      acc = acc + outer
    case Right(v)
      acc = acc - v
    case Two(a, b)
      acc = acc + a + b
    case Empty
      acc = -1
  end
  match pairC
    case Two(a, b)
      acc = acc + a * 10 + b
    else
      acc = -999
  end
  match 2
    case 1
      acc = acc + 1
    case 2
      let bonus = 4
      acc = acc + bonus
    else
      acc = acc + 9
  end
  return p.a * 10000 + p.b * 100 + q.a + acc + outer
end
"#;

#![allow(dead_code)]
//! Shared SAL source fixtures reused across native AOT, LLVM, and WebAssembly parity suites.

/// Scalar/record `edit` parameters, value semantics, and `Decimal` `edit` loop fixture shared
/// verbatim by `aot_parity` and `wasm_parity`.
pub const SCALAR_EDIT_SAL: &str = "\
unit Cents: Int\n\
record A\n  v: Int\nend\n\
record B\n  a: A\nend\n\
record C\n  b: B\nend\n\
record DecBox\n  amt: Decimal\nend\n\
record Point\n  x: Int\n  y: Int\nend\n\
choice Shape\n  Dot\n  Rect(w: Int, h: Int)\n  Shifted(origin: Point, pad: Int)\nend\n\
record Canvas\n  origin: Point\n  active: Shape\nend\n\
function inc(edit x: Int) returns Unit do x = x + 1 end\n\
function incRet(edit x: Int) returns Int\ndo\n  x = x + 1\n  return x * 10\nend\n\
function fwd2(edit x: Int) returns Unit do inc(edit x) end\n\
function fwd1(edit x: Int) returns Unit\ndo\n  fwd2(edit x)\n  x = x + 2\nend\n\
function toggle(edit b: Bool) returns Unit do b = not b end\n\
function incU8(edit u: UInt8) returns Unit do u = u + 1 end\n\
function addF64(edit f: Float64, d: Float64) returns Unit do f = f + d end\n\
function addCents(edit c: Cents, d: Cents) returns Unit do c = c + d end\n\
function addDec(edit d: Decimal, delta: Decimal) returns Unit\ndo\n  let tmp: Decimal = delta + 0.0\n  d = d + tmp\nend\n\
function fwdDec2(edit d: Decimal) returns Unit do addDec(edit d, 0.2) end\n\
function fwdDec1(edit d: Decimal) returns Unit do fwdDec2(edit d) end\n\
function areaOf(s: Shape) returns Int\ndo\n  match s\n    case Dot\n      return 1\n    case Rect(w, h)\n      return w * h\n    case Shifted(pt, pad)\n      return pt.x + pt.y + pad\n  end\n  return 0\nend\n\
function bumpScalar(edit v: Int, delta: Int) returns Unit do v = v + delta end\n\
function mutateNested(edit c: Canvas, dx: Int) returns Int\ndo\n  c.origin.x = c.origin.x + dx\n  return areaOf(c.active) + c.origin.x\nend\n\
function valueSemanticsCheck() returns Int\ndo\n  let mut a = Canvas(origin: Point(x: 3, y: 4), active: Rect(w: 5, h: 6))\n  let mut b = a\n  b.origin.x = 99\n  let r1 = mutateNested(edit a, 7)\n  let mut counter: Int = 5\n  bumpScalar(edit counter, 8)\n  return r1 + a.origin.x + b.origin.x + counter\nend\n\
function scalarEditTypesCheck() returns Int\ndo\n  let mut n = 41\n  inc(edit n)\n  if n != 42\n    return -1\n  end\n  let mut r = 4\n  let ret = incRet(edit r)\n  if r != 5 or ret != 50\n    return -2\n  end\n  let mut flag = false\n  toggle(edit flag)\n  if not flag\n    return -3\n  end\n  let mut u: UInt8 = 250\n  incU8(edit u)\n  if (u as Int) != 251\n    return -4\n  end\n  let mut f: Float64 = 1.5\n  addF64(edit f, 2.5)\n  if (f as Int) != 4\n    return -5\n  end\n  let mut cents: Cents = 100 Cents\n  addCents(edit cents, 25 Cents)\n  if (cents as Int) != 125\n    return -6\n  end\n  let mut a = A(v: 9)\n  inc(edit a.v)\n  let mut c = C(b: B(a: A(v: 19)))\n  inc(edit c.b.a.v)\n  let mut fw = 7\n  fwd1(edit fw)\n  fwd1(edit c.b.a.v)\n  let mut loopN = 0\n  let mut i = 0\n  while i < 5\n    inc(edit loopN)\n    i = i + 1\n  end\n  return n + (u as Int) + (f as Int) + (cents as Int) + a.v + c.b.a.v + fw + loopN\nend\n\
function decimalEditCheck() returns Int\ndo\n  let mut d: Decimal = 0.1\n  addDec(edit d, 0.2)\n  if d != 0.3\n    return -1\n  end\n  fwdDec1(edit d)\n  if d != 0.5\n    return -2\n  end\n  let mut bx = DecBox(amt: 1.25)\n  addDec(edit bx.amt, 0.75)\n  if bx.amt != 2.0\n    return -3\n  end\n  let mut acc: Decimal = 0.0\n  let mut i = 0\n  while i < 10\n    addDec(edit acc, 0.1)\n    i = i + 1\n  end\n  if acc != 1.0\n    return -4\n  end\n  return ((d + bx.amt + acc) * 10.0) as Int\nend\n";

mod common;

use common::{check_sal, lock_and_reset};
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::{JitError, compile_module_native};
use sal_core::parse_module;

fn compile_checked(src: &str) -> sal_native::CompiledModule {
    compile_module_native(&check_sal(src)).expect("JIT compile SAL module")
}

#[test]
fn nested_records_two_and_three_levels_reads_writes_and_returns() {
    let src = r#"
record Empty
end
record WithEmpty
  e: Empty
  x: Int
end
record A
  v: Int
  flag: Bool
  byte: UInt8
end
record B
  a: A
  w: Int
  f: Float32
end
record C
  b: B
  tag: Int
  z: Float64
end
function makeA(v: Int, byte: UInt8) returns A do return A(v: v, flag: v > 0, byte: byte) end
function makeB(v: Int, w: Int) returns B do return B(w: w, a: makeA(v, 7 as UInt8), f: 1.5 as Float32) end
function makeC(v: Int, w: Int, tag: Int) returns C do return C(b: makeB(v, w), tag: tag, z: 2.5) end
function extractA(c: C) returns A do return c.b.a end
function takeA(a: A) returns Int
do
  if a.flag
    return a.v * 10 + (a.byte as Int)
  end
  return -a.v
end
function testDeepRecords() returns Int
do
  let we = WithEmpty(e: Empty(), x: 5)
  var c = makeC(12, 30, 4)
  let r1 = c.b.a.v + c.b.w + c.tag + we.x
  let r2 = makeC(3, 9, 1).b.a.v + B(a: A(v: 6, flag: true, byte: 2 as UInt8), w: 8, f: 0.5 as Float32).a.v
  let savedA = c.b.a
  c.b.a.v = 99
  c.b.a.byte = 15 as UInt8
  c.b.w = 40
  let afterScalarWrite = takeA(c.b.a) + c.b.w + savedA.v
  c.b.a = A(v: 7, flag: true, byte: 3 as UInt8)
  let fromExtract = takeA(extractA(c))
  c.b = B(a: A(v: 11, flag: true, byte: 4 as UInt8), w: 22, f: 3.5 as Float32)
  let zInt = c.z as Int
  let fInt = (c.b.f * (2.0 as Float32)) as Int
  return r1 + r2 + afterScalarWrite + fromExtract + c.b.a.v + c.b.w + zInt + fInt
end
"#;
    let jit = compile_checked(src);
    // r1=51, r2=9, afterScalarWrite=1057, fromExtract=73, tail=42 => 1232
    assert_eq!(jit.call_i64("testDeepRecords", &[]).expect("testDeepRecords"), 1232);
}

#[test]
fn nested_edit_subrecord_and_self_aliasing() {
    let src = r#"
record A
  v: Int
end
record B
  a: A
  w: Int
end
record C
  b: B
  k: Int
end
record PairB
  first: B
  second: B
end
function bumpA(edit a: A, delta: Int) returns Unit do a.v = a.v + delta end
function bumpB(edit b: B) returns Unit
do
  b.a.v = b.a.v + 1
  bumpA(edit b.a, 4)
  b.w = b.w + b.a.v
end
function bumpC(edit c: C) returns Unit
do
  c.b.a.v = c.b.a.v + 2
  bumpA(edit c.b.a, 3)
  c.b.a = A(v: c.b.a.v * 2)
  bumpB(edit c.b)
end
function testEditAndAlias() returns Int
do
  var b = B(a: A(v: 10), w: 3)
  bumpA(edit b.a, 5)
  b = B(a: b.a, w: b.a.v)
  let s1 = b.a.v * 100 + b.w
  b = B(a: A(v: b.w + 1), w: b.a.v + 2)
  let s2 = b.a.v * 100 + b.w
  var c = C(b: B(a: A(v: 5), w: 1), k: 9)
  bumpC(edit c)
  c.b = B(a: c.b.a, w: c.b.a.v + 7)
  let s3 = c.b.a.v * 100 + c.b.w
  var p = PairB(first: B(a: A(v: 1), w: 2), second: B(a: A(v: 8), w: 9))
  p = PairB(first: p.second, second: p.first)
  let s4 = p.first.a.v * 1000 + p.first.w * 100 + p.second.a.v * 10 + p.second.w
  return s1 + s2 + s3 + s4
end
"#;
    let jit = compile_checked(src);
    // s1=1515, s2=1617, s3=2532, s4=8912 => 14576
    assert_eq!(jit.call_i64("testEditAndAlias", &[]).expect("testEditAndAlias"), 14576);
}

#[test]
fn nested_choices_and_records_match_and_edit() {
    let src = r#"
record A
  v: Int
end
record B
  a: A
  w: Int
end
choice Wrapper
  HasB(b: B)
  Empty
end
choice Outer
  Wrap(inner: Wrapper, extra: A)
  Plain(n: Int)
end
record Holder
  id: Int
  w: Wrapper
  b: B
end
function scoreB(b: B) returns Int do return b.a.v * 10 + b.w end
function setHolderW(edit w: Wrapper, b: B) returns Unit do w = HasB(b: b) end
function getHolderW(h: Holder) returns Wrapper do return h.w end
function unwrapScore(w: Wrapper) returns Int
do
  match w
    case HasB(b)
      return scoreB(b)
    case Empty
      return 0
  end
  return -1
end
function evalOuter(o: Outer) returns Int
do
  match o
    case Wrap(inner, extra)
      match inner
        case HasB(b)
          return scoreB(b) + extra.v
        case Empty
          return extra.v
      end
    case Plain(n)
      return n
  end
  return -1
end
function testChoices() returns Int
do
  var w = HasB(b: B(a: A(v: 3), w: 4))
  var fromMutMatch = 0
  match w
    case HasB(b)
      w = Empty
      fromMutMatch = b.a.v * 10 + b.w
    case Empty
      fromMutMatch = -100
  end
  let afterClear = unwrapScore(w)
  var h = Holder(id: 2, w: Empty, b: B(a: A(v: 6), w: 7))
  setHolderW(edit h.w, B(a: A(v: 8), w: 9))
  let fromEditW = unwrapScore(getHolderW(h))
  h.w = HasB(b: h.b)
  var fromFieldMatch = 0
  match h.w
    case HasB(b)
      fromFieldMatch = b.a.v * 10 + b.w
    case Empty
      fromFieldMatch = -200
  end
  let o1 = Wrap(inner: h.w, extra: A(v: 5))
  let o2 = Wrap(inner: Empty, extra: A(v: 11))
  let o3 = Plain(n: 13)
  return fromMutMatch + afterClear + fromEditW + fromFieldMatch + evalOuter(o1) + evalOuter(o2) + evalOuter(o3)
end
"#;
    let jit = compile_checked(src);
    // 34 + 0 + 89 + 67 + 72 + 11 + 13 = 286
    assert_eq!(jit.call_i64("testChoices", &[]).expect("testChoices"), 286);
}

const NESTED_DEC_SAL: &str = r#"
extern function sal_rt_live_allocations() returns Int
record Money
  amt: Decimal
end
record Account
  m: Money
  fee: Decimal
end
record Ledger
  acc: Account
  bonus: Decimal
end
choice Payout
  Paid(ledger: Ledger)
  Deferred(m: Money)
  Nothing
end
choice OuterPayout
  Wrapped(p: Payout)
  Direct(d: Decimal)
end
record Envelope
  tag: Int
  payout: Payout
end
function makeLedger(base: Int) returns Ledger
do
  let t1 = (base as Decimal) + (0.25 as Decimal)
  let t2 = (t1 + (0.75 as Decimal)) - (0.5 as Decimal)
  let fee = (0.25 as Decimal) + (0.25 as Decimal)
  let bonus = (1.5 as Decimal) + (0.5 as Decimal)
  return Ledger(acc: Account(m: Money(amt: t2), fee: fee), bonus: bonus)
end
function bumpMoney(edit m: Money) returns Unit
do
  let delta = (0.25 as Decimal) + (0.25 as Decimal)
  m.amt = m.amt + delta
end
function bumpLedger(edit l: Ledger) returns Unit
do
  bumpMoney(edit l.acc.m)
  let extra = (0.5 as Decimal) + (0.5 as Decimal)
  l.bonus = l.bonus + extra
end
function makeEnvelope(kind: Int) returns Envelope
do
  if kind == 1
    var l = makeLedger(10)
    bumpLedger(edit l)
    return Envelope(tag: 1, payout: Paid(ledger: l))
  end
  if kind == 2
    var m = Money(amt: (2.5 as Decimal) + (1.5 as Decimal))
    bumpMoney(edit m)
    return Envelope(tag: 2, payout: Deferred(m: m))
  end
  return Envelope(tag: 0, payout: Nothing)
end
function makeOuterPayout() returns OuterPayout
do
  var l = makeLedger(4)
  bumpLedger(edit l)
  return Wrapped(p: Paid(ledger: l))
end
function replacePayout(edit env: Envelope) returns Unit
do
  var l = makeLedger(20)
  bumpLedger(edit l)
  env.payout = Paid(ledger: l)
end
function sumPayout(p: Payout) returns Decimal
do
  match p
    case Paid(l)
      return l.acc.m.amt + l.acc.fee + l.bonus
    case Deferred(m)
      return m.amt
    case Nothing
      return 1.0 as Decimal
  end
  return 0.0 as Decimal
end
function evalNestedDecimal() returns Int
do
  var e1 = makeEnvelope(1)
  var total = sumPayout(e1.payout) + sumPayout(makeEnvelope(2).payout) + sumPayout(makeEnvelope(0).payout)
  replacePayout(edit e1)
  total = total + sumPayout(e1.payout)
  let op = makeOuterPayout()
  match op
    case Wrapped(p)
      total = total + sumPayout(p)
    case Direct(d)
      total = total + d
  end
  return (total * (10.0 as Decimal)) as Int
end
function loopNestedDecimals() returns Int
do
  var i = 0
  var peak = 0
  while i < 10
    var env = makeEnvelope(1)
    replacePayout(edit env)
    let _op = makeOuterPayout()
    let live = sal_rt_live_allocations()
    if live > peak
      peak = live
    end
    i = i + 1
  end
  return peak
end
"#;

#[test]
fn nested_decimal_records_and_choices_zero_leaks() {
    let _guard = lock_and_reset();
    let jit = compile_checked(NESTED_DEC_SAL);
    // e1=14.5, e2=4.5, e0=1.0, replaced e1=24.5, op(base=4 => 4.5+0.5=5.0, fee=0.5, bonus=3.0 => 8.5)
    // total = 53.0 => * 10 = 530
    for _ in 0..5 {
        assert_eq!(jit.call_i64("evalNestedDecimal", &[]).expect("evalNestedDecimal"), 530);
        assert_eq!(sal_rt_live_allocations(), 0, "evalNestedDecimal leaked Decimal handles");
        let peak = jit.call_i64("loopNestedDecimals", &[]).expect("loopNestedDecimals");
        assert!(peak <= 120, "callee nested decimal temps accumulated mid-loop: peak={peak}");
        assert_eq!(sal_rt_live_allocations(), 0, "loopNestedDecimals leaked Decimal handles");
    }
}

#[test]
fn cyclic_aggregate_layouts_rejected_cleanly() {
    let cases = [
        "record SelfLoop\n  next: SelfLoop\nend\nfunction f() returns Int do return 0 end",
        "record Ping\n  q: Pong\nend\nrecord Pong\n  p: Ping\nend\nfunction f() returns Int do return 0 end",
        "choice Tree\n  Branch(child: Tree)\n  Leaf\nend\nfunction f() returns Int do return 0 end",
        "record RecC\n  c: ChR\nend\nchoice ChR\n  Wrap(r: RecC)\n  Nil\nend\nfunction f() returns Int do return 0 end",
    ];
    for src in cases {
        let module = parse_module(src).expect("parse cyclic aggregate module");
        let err = compile_module_native(&module).err();
        assert!(
            matches!(err, Some(JitError::Lower { .. })),
            "expected cyclic layout JitError::Lower for:\n{src}\ngot: {err:?}"
        );
    }
}

#[test]
fn scalar_edit_params_and_fields_mutate_caller_in_jit() {
    let _guard = lock_and_reset();
    let src = concat!(
        "unit Cents: Int\nrecord A\n  v: Int\nend\nrecord B\n  a: A\nend\nrecord C\n  b: B\nend\nrecord DecBox\n  amt: Decimal\nend\nrecord Point\n  x: Int\n  y: Int\nend\nchoice Shape\n  Dot\n  Rect(w: Int, h: Int)\nend\nrecord Canvas\n  origin: Point\n  active: Shape\nend\n",
        "function inc(edit x: Int) returns Unit do x = x + 1 end\nfunction inner(edit x: Int) returns Unit do x = x + 3 end\nfunction outer(edit x: Int) returns Unit do inner(edit x) end\nfunction swap(edit a: Int, edit b: Int) returns Unit do\n  let t = a\n  a = b\n  b = t\nend\nfunction bumpU8(edit b: UInt8) returns Unit do b = b + (5 as UInt8) end\nfunction scaleF64(edit f: Float64) returns Unit do f = f * 2.5 end\nfunction flipBool(edit flag: Bool) returns Unit do flag = not flag end\nfunction addCents(edit c: Cents, d: Cents) returns Unit do c = c + d end\nfunction addTax(edit d: Decimal) returns Unit do d = d * (1.1 as Decimal) end\nfunction fwdTax(edit d: Decimal) returns Unit do addTax(edit d) end\n",
        "function areaOf(s: Shape) returns Int do\n  match s\n    case Dot\n      return 1\n    case Rect(w, h)\n      return w * h\n  end\n  return 0\nend\nfunction bumpScalar(edit v: Int, delta: Int) returns Unit do v = v + delta end\nfunction mutateNested(edit c: Canvas, dx: Int) returns Int do\n  c.origin.x = c.origin.x + dx\n  return areaOf(c.active) + c.origin.x\nend\nfunction entryInc() returns Int do\n  var n = 41\n  inc(edit n)\n  return n\nend\n",
        "function testScalarsAndFields() returns Int do\n  var b: UInt8 = 7 as UInt8\n  bumpU8(edit b)\n  var f: Float64 = 4.0\n  scaleF64(edit f)\n  var flag: Bool = false\n  flipBool(edit flag)\n  var c = 15 Cents\n  addCents(edit c, 27 Cents)\n  var a = A(v: 9)\n  inc(edit a.v)\n  var deep = C(b: B(a: A(v: 19)))\n  inc(edit deep.b.a.v)\n  outer(edit deep.b.a.v)\n  var fw = 30\n  outer(edit fw)\n  var i = 0\n  while i < 3\n    inc(edit fw)\n    i = i + 1\n  end\n  var p = 1\n  var q = 2\n  swap(edit p, edit q)\n  var flagInt = 0\n  if flag\n    flagInt = 1\n  end\n  return (b as Int) + (f as Int) + flagInt + (c as Int) + a.v + deep.b.a.v + fw + p * 10 + q\nend\n",
        "function testEditDecimal() returns Int do\n  var d: Decimal = 100.0 as Decimal\n  addTax(edit d)\n  fwdTax(edit d)\n  var db = DecBox(amt: 10.0 as Decimal)\n  addTax(edit db.amt)\n  return ((d + db.amt) * (100.0 as Decimal)) as Int\nend\nfunction valueSemanticsCheck() returns Int do\n  var a = Canvas(origin: Point(x: 3, y: 4), active: Rect(w: 5, h: 6))\n  var b = a\n  b.origin.x = 99\n  let r1 = mutateNested(edit a, 7)\n  var counter: Int = 5\n  bumpScalar(edit counter, 8)\n  return r1 + a.origin.x + b.origin.x + counter\nend\n",
    );
    let jit = compile_checked(src);
    assert_eq!(jit.call_i64("entryInc", &[]).expect("entryInc"), 42);
    assert_eq!(jit.call_i64("testScalarsAndFields", &[]).expect("testScalarsAndFields"), 155);
    for _ in 0..3 { assert_eq!(jit.call_i64("testEditDecimal", &[]).expect("testEditDecimal"), 13200); assert_eq!(sal_rt_live_allocations(), 0); }
    assert_eq!(jit.call_i64("valueSemanticsCheck", &[]).expect("valueSemanticsCheck"), 162);
    assert!(matches!(jit.call_i64("inc", &[1]), Err(JitError::SignatureMismatch { .. })));
}

//! Rich SAL feature generators: Record/edit/Choice/match, Pool/CoW, Emitter subsets, and Negative cases.

use crate::rng::Rng;
use sal_codegen::EmitTarget;

pub struct RichJitCase {
    pub seed: u64,
    pub source: String,
    pub expected: i64,
}

/// Generates a SAL module exercising `Record`, `edit`, `Choice`, exhaustive `match`, `while`,
/// short-circuit `and`/`or`, and `as` casts with an exact expected `i64` result.
pub fn generate_rich_jit_case(rng: &mut Rng, seed: u64) -> RichJitCase {
    let init_a = rng.range_i64(-80, 80);
    let init_b = rng.range_i64(1, 40);
    let steps = rng.range_i64(1, 5);
    let kind = rng.range_i64(0, 2);
    let byte_seed = rng.range_i64(1, 200);

    let mut cur_a = init_a;
    let mut cur_b = init_b;
    let mut i = 0i64;
    while i < steps {
        cur_a += cur_b + i;
        if cur_b != 0 && (cur_a / cur_b) > 0 {
            cur_b += 1;
        }
        i += 1;
    }
    let choice_val = match kind {
        0 => byte_seed,
        1 => cur_a * 2,
        _ => cur_a + cur_b * 3,
    };
    let expected = cur_a + cur_b + choice_val;

    let source = format!(
        "record Counter\n  a: Int\n  b: Int\nend\n\n\
         choice Action\n  Idle\n  Scale(v: Int)\n  Combine(x: Int, y: Int)\nend\n\n\
         function bump(edit c: Counter, delta: Int) returns Int\n  effects none\ndo\n  c.a = c.a + c.b + delta\n  if c.b != 0 and (c.a / c.b) > 0\n    c.b = c.b + 1\n  end\n  return c.a\nend\n\n\
         function makeAction(k: Int, x: Int, y: Int) returns Action\n  effects none\ndo\n  match k\n    case 0\n      return Idle\n    case 1\n      return Scale(x)\n    else\n      return Combine(x, y)\n  end\nend\n\n\
         function evalAction(act: Action, fallback: UInt8) returns Int\n  effects none\ndo\n  match act\n    case Idle\n      return fallback as Int\n    case Scale(v)\n      return v * 2\n    case Combine(x, y)\n      return x + y * 3\n  end\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n  let mut c = Counter(a: {init_a}, b: {init_b})\n  let mut i = 0\n  while i < {steps}\n    let _r = bump(edit c, i)\n    i = i + 1\n  end\n  let fb: UInt8 = {byte_seed}\n  let act = makeAction({kind}, c.a, c.b)\n  return c.a + c.b + evalAction(act, fb)\nend\n"
    );
    RichJitCase {
        seed,
        source,
        expected,
    }
}

/// Generates a zero-leak JIT module exercising generational `Pool` (ABA + OOM + drop)
/// and CoW `List` / `Map` (clone + split + isolation + drop) with an exact expected `i64`.
pub fn generate_pool_cow_case(rng: &mut Rng, seed: u64) -> RichJitCase {
    let v0 = rng.range_i64(10, 500);
    let v1 = rng.range_i64(10, 500);
    let v2 = rng.range_i64(10, 500);
    let mkey = rng.range_i64(1, 50);
    let mval1 = rng.range_i64(10, 400);
    let mval2 = rng.range_i64(401, 900);
    let expected = v2 + v1 + v0 + mval1 + mval2;

    let source = format!(
        "extern function sal_rt_pool_drop(handle: Int) returns Int effects [alloc]\n\n\
         function entry() returns Int\n  effects [alloc]\ndo\n  let p = poolNewBounded(2)\n  let id0 = poolAlloc(p, {v0})\n  let id1 = poolAlloc(p, {v1})\n  let oom = poolAlloc(p, 999)\n  let freed = poolFree(p, id0)\n  let stale = poolIsLive(p, id0)\n  let newId = poolAlloc(p, {v2})\n  let abaDead = poolIsLive(p, id0)\n  let pSum = poolGet(p, newId) + poolGet(p, id1)\n  let pd = sal_rt_pool_drop(p)\n  let xs = listNew()\n  let _p1 = listPush(xs, {v0})\n  let ys = listClone(xs)\n  let _s1 = listSet(ys, 0, {v2})\n  let listOk = listGet(xs, 0) == {v0} and listGet(ys, 0) == {v2}\n  let ld1 = listDrop(xs)\n  let ld2 = listDrop(ys)\n  let m1 = mapNew()\n  let _ms1 = mapSet(m1, {mkey}, {mval1})\n  let m2 = mapClone(m1)\n  let _ms2 = mapSet(m2, {mkey}, {mval2})\n  let mSum = mapGet(m1, {mkey}) + mapGet(m2, {mkey})\n  let md1 = mapDrop(m1)\n  let md2 = mapDrop(m2)\n  if oom == -1 and freed and (not stale) and (not abaDead) and pd == 1 and listOk and ld1 and ld2 and md1 and md2\n    return pSum + {v0} + mSum\n  end\n  return -999999\nend\n"
    );
    RichJitCase {
        seed,
        source,
        expected,
    }
}

pub struct EmitSupportedCase {
    pub seed: u64,
    pub source: String,
    pub expected: i64,
}

/// Generates a rich SAL module exercising nested `Record`/`STRUCT`, `Choice`, exhaustive `match`,
/// narrowing casts, and checked arithmetic that all 6 host+PLC targets (`C`, `Rust`, `JS`, `Swift`,
/// `Kotlin`, `ST`) must emit cleanly, with an exact oracle for C11/JS execution.
pub fn generate_emit_supported_case(rng: &mut Rng, seed: u64) -> EmitSupportedCase {
    let reading = rng.range_i64(-150, 150);
    let divisor = rng.range_i64(1, 9);
    let byte_bias = rng.range_i64(0, 120);
    let limit = rng.range_i64(1, 5);
    let flag = rng.next_bool();
    let active = rng.next_bool();

    let mut acc = if flag {
        reading / divisor
    } else {
        reading + byte_bias
    };
    let mut i = 0i64;
    while i < limit {
        acc += byte_bias + i;
        i += 1;
    }
    let mode_w = if active { 2 } else { 1 };
    let mode_lit = if active { "Active" } else { "Idle" };

    let source = format!(
        "unit Millis: Int\n\n\
         record InnerMetric\n  reading: Int\n  ok: Bool\nend\n\n\
         record TelemetryFrame\n  metric: InnerMetric\n  bias: UInt8\nend\n\n\
         choice LinkMode\n  Idle\n  Active\nend\n\n\
         function modeWeight(m: LinkMode) returns Int\n  effects none\ndo\n\
           let mut w: Int = 0\n\
           match m\n\
             case Idle\n\
               w = 1\n\
             case Active\n\
               w = 2\n\
           end\n\
           return w\nend\n\n\
         function computeFrame(f: TelemetryFrame, m: LinkMode, divBy: Int) returns Int\n  effects none\ndo\n\
           let wideBias: Int = f.bias as Int\n\
           let smallBias: Int8 = f.bias as Int8\n\
           let mut acc: Int = 0\n\
           if f.metric.ok and 0 < divBy\n\
             acc = f.metric.reading / divBy\n\
           else\n\
             acc = f.metric.reading + wideBias\n\
           end\n\
           let mut i: Int = 0\n\
           while i < {limit}\n\
             acc = acc + (smallBias as Int) + i\n\
             i = i + 1\n\
           end\n\
           return acc + modeWeight(m)\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n\
           let frame = TelemetryFrame(metric: InnerMetric(reading: {reading}, ok: {flag}), bias: {byte_bias})\n\
           let mode: LinkMode = {mode_lit}\n\
           return computeFrame(frame, mode, {divisor})\nend\n"
    );
    EmitSupportedCase {
        seed,
        source,
        expected: acc + mode_w,
    }
}

pub struct EmitUnsupportedCase {
    pub label: &'static str,
    pub source: String,
    pub must_reject_targets: &'static [EmitTarget],
}

const ALL_EMIT_TARGETS: [EmitTarget; 7] = [
    EmitTarget::C,
    EmitTarget::Rust,
    EmitTarget::Swift,
    EmitTarget::Kotlin,
    EmitTarget::Js,
    EmitTarget::St,
    EmitTarget::Wgsl,
];

pub fn generate_emit_unsupported_case(rng: &mut Rng) -> EmitUnsupportedCase {
    const PAYLOAD_REJECT_TARGETS: [EmitTarget; 2] = [EmitTarget::Wgsl, EmitTarget::St];
    // C11 scrubs stack `Secret<T>` with `sal_volatile_zero` (SAL 1.1.4); host targets reject it.
    const NON_C_EMIT_TARGETS: [EmitTarget; 6] =
        [EmitTarget::Rust, EmitTarget::Swift, EmitTarget::Kotlin, EmitTarget::Js, EmitTarget::St, EmitTarget::Wgsl];
    const CASES: [(&str, &str, &[EmitTarget]); 6] = [
        (
            "generic_result_gpu_plc",
            "record Outcome\n  res: Result<Int, Int>\nend\n",
            &PAYLOAD_REJECT_TARGETS,
        ),
        (
            "generic_own",
            "record OwnedBox\n  item: Own<Int>\nend\n",
            &ALL_EMIT_TARGETS,
        ),
        (
            "generic_pool_id",
            "record NodeHolder\n  pool: Pool<Int>\n  root: Id<Int>\nend\n",
            &ALL_EMIT_TARGETS,
        ),
        (
            "generic_list_map",
            "record Store\n  items: List<Int>\n  index: Map<Int, Int>\nend\n",
            &ALL_EMIT_TARGETS,
        ),
        (
            "generic_secret_option",
            "record Vault\n  key: Secret<Int>\n  opt: Option<Int>\nend\n",
            &NON_C_EMIT_TARGETS,
        ),
        (
            "interface_decl",
            "interface Clock\n  function now() returns Int\nend\n",
            &ALL_EMIT_TARGETS,
        ),
    ];
    let (label, source, must_reject_targets) = CASES[rng.range(CASES.len())];
    EmitUnsupportedCase {
        label,
        source: source.to_string(),
        must_reject_targets,
    }
}

/// Generates advanced SAL constructs (`Decimal`, `match`, narrowing `as`, payload `choice`)
/// where every target must either emit clean placeholder-free code or fail-closed `EmitError`.
pub fn generate_emit_edge_case(rng: &mut Rng) -> (&'static str, String) {
    let n = rng.range_i64(1, 99);
    match rng.range(4) {
        0 => (
            "decimal_body",
            format!(
                "function decAdd(a: Decimal, b: Decimal) returns Decimal\n  effects none\ndo\n  return a + b + {n}.5\nend\n"
            ),
        ),
        1 => (
            "match_stmt",
            "choice Mode\n  Off\n  On\nend\nfunction code(m: Mode) returns Int\n  effects none\ndo\n  match m\n    case Off\n      return 0\n    case On\n      return 1\n  end\nend\n"
                .to_string(),
        ),
        2 => (
            "narrowing_cast",
            "function narrow(x: Int) returns Int8\n  effects none\ndo\n  return x as Int8\nend\n"
                .to_string(),
        ),
        _ => (
            "payload_choice",
            "choice Event\n  Empty\n  Click(x: Int, y: Int)\nend\n".to_string(),
        ),
    }
}

pub struct NegativeCase {
    pub label: &'static str,
    pub source: String,
    pub expected_substr: &'static str,
}

/// Adversarial soundness generator covering linear `must` leaks, `Secret<T>` sink leaks,
/// effect violations, MVS aliasing, unit mismatches, and non-exhaustive `match`.
pub fn generate_negative_case(rng: &mut Rng) -> NegativeCase {
    const TICKET: &str = "must record Ticket\n  id: Int\nend\n";
    const CONSUME: &str = "extern function consume(take t: Ticket) returns Int effects [ffi]\n";
    const CELL: &str = "record Cell\n  v: Int\nend\n";
    const SINKS: [&str; 5] = ["log", "net", "io", "ffi", "hw"];
    const EFFS: [&str; 4] = ["io", "net", "alloc", "log"];

    let k = rng.range_i64(1, 500);
    let (label, source, expected_substr) = match rng.range(9) {
        0 => (
            "must_leak",
            format!("{TICKET}function bad() returns Int\n  effects none\ndo\n  let t = Ticket(id: {k})\n  return 0\nend\n"),
            "must",
        ),
        1 => (
            "must_double_take",
            format!("{TICKET}{CONSUME}function bad() returns Int\n  effects [ffi]\ndo\n  let t = Ticket(id: {k})\n  let a = consume(take t)\n  return consume(take t)\nend\n"),
            "moved",
        ),
        2 => (
            "must_asymmetric_if",
            format!("{TICKET}{CONSUME}function bad(flag: Bool) returns Int\n  effects [ffi]\ndo\n  let t = Ticket(id: {k})\n  if flag\n    let a = consume(take t)\n  else\n    let b = {k}\n  end\n  return 0\nend\n"),
            "branch",
        ),
        3 => {
            let eff = SINKS[rng.range(SINKS.len())];
            (
                "secret_sink_leak",
                format!("extern function sink(s: Secret<Int>) returns Unit effects [{eff}, ffi]\nfunction bad(s: Secret<Int>) returns Unit\n  effects [{eff}, ffi]\ndo\n  sink(s)\n  return\nend\n"),
                "information-flow",
            )
        }
        4 => {
            let eff = EFFS[rng.range(EFFS.len())];
            (
                "effect_violation",
                format!("function impure(x: Int) returns Int\n  effects [{eff}]\ndo\n  return x + {k}\nend\nfunction bad() returns Int\n  effects none\ndo\n  return impure({k})\nend\n"),
                "effect violation",
            )
        }
        5 => (
            "mvs_edit_edit_alias",
            format!("{CELL}function clash(edit a: Cell, edit b: Cell) returns Int\n  effects none\ndo\n  return a.v + b.v\nend\nfunction bad() returns Int\n  effects none\ndo\n  let mut c = Cell(v: {k})\n  return clash(edit c, edit c)\nend\n"),
            "MVS aliasing",
        ),
        6 => (
            "mvs_take_read_alias",
            format!("{CELL}function clash(take a: Cell, b: Cell) returns Int\n  effects none\ndo\n  return a.v + b.v\nend\nfunction bad() returns Int\n  effects none\ndo\n  let c = Cell(v: {k})\n  return clash(take c, c)\nend\n"),
            "MVS aliasing",
        ),
        7 => (
            "non_exhaustive_match",
            "choice State\n  Init\n  Run\n  Fault\nend\nfunction bad(s: State) returns Int\n  effects none\ndo\n  match s\n    case Init\n      return 0\n    case Run\n      return 1\n  end\n  return 2\nend\n"
                .to_string(),
            "Fault",
        ),
        _ => (
            "unit_mismatch",
            format!("unit Volts: Int\nunit Amps: Int\nfunction bad() returns Int\n  effects none\ndo\n  let x = {k} Volts + 2 Amps\n  return 0\nend\n"),
            "mismatched types",
        ),
    };
    NegativeCase {
        label,
        source,
        expected_substr,
    }
}

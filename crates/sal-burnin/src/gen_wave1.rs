//! Wave 1 generators for `sal-burnin`: nested Record/Choice differential cases,
//! scalar `edit` parity cases, rich multi-target host emitter cases, and WGSL GPU valid + illegal cases.

use crate::gen_rich::{EmitSupportedCase, RichJitCase};
use crate::rng::Rng;

/// Generates a SAL module with nested `Record` inside `Record`, payload `Choice` containing
/// nested `Record`, `Record` holding a `Choice`, nested `edit` paths, self-aliasing updates,
/// and exhaustive `match` with an exact `i64` oracle (`Ref == JIT == WASM == AOT`).
pub fn generate_nested_agg_case(rng: &mut Rng, seed: u64) -> RichJitCase {
    let x0 = rng.range_i64(-30, 30);
    let y0 = rng.range_i64(-30, 30);
    let s0 = rng.range_i64(1, 8);
    let delta = rng.range_i64(-10, 15);
    let mult = rng.range_i64(1, 9);
    let tag = rng.range_i64(-20, 40);
    let variant = rng.range(3);

    // Mirror bumpBox(edit bx, delta) then self-aliasing swap of leaf fields.
    let bx_scale = s0 + 1;
    let bx_leaf_x = y0 + 1;
    let bx_leaf_y = x0 + delta;

    let (init_pkt, acc) = match variant {
        0 => ("Empty".to_string(), mult * 3 + 1),
        1 => {
            let nx = x0 + mult;
            let ny = y0 * 2;
            (
                format!("Single(item: Leaf(x: {x0}, y: {y0}))"),
                nx + ny * 2 + 3 * 5 + mult,
            )
        }
        _ => {
            let nx = x0 * s0 + tag;
            (
                format!("Wrapped(boxVal: NodeBox(leaf: Leaf(x: {x0}, y: {y0}), scale: {s0}), bonus: {tag})"),
                nx * 3 + y0,
            )
        }
    };
    let expected = bx_leaf_x * 10 + bx_leaf_y + bx_scale + acc + tag;

    let source = format!(
        "record Leaf\n  x: Int\n  y: Int\nend\n\n\
         record NodeBox\n  leaf: Leaf\n  scale: Int\nend\n\n\
         choice Packet\n  Empty\n  Single(item: Leaf)\n  Wrapped(boxVal: NodeBox, bonus: Int)\nend\n\n\
         record Envelope\n  pkt: Packet\n  tag: Int\nend\n\n\
         function bumpLeaf(edit l: Leaf, d: Int) returns Unit\n  effects none\ndo\n\
           l.x = l.x + d\n  l.y = l.y + 1\n  return\nend\n\n\
         function bumpBox(edit b: NodeBox, d: Int) returns Unit\n  effects none\ndo\n\
           bumpLeaf(edit b.leaf, d)\n  b.scale = b.scale + 1\n  return\nend\n\n\
         function transformPkt(p: Packet, mult: Int) returns Packet\n  effects none\ndo\n\
           let mut out: Packet = Empty\n\
           match p\n\
             case Empty\n\
               out = Single(item: Leaf(x: mult, y: 1))\n\
             case Single(item)\n\
               out = Wrapped(boxVal: NodeBox(leaf: Leaf(x: item.x + mult, y: item.y * 2), scale: 3), bonus: mult)\n\
             case Wrapped(boxVal, bonus)\n\
               out = Single(item: Leaf(x: boxVal.leaf.x * boxVal.scale + bonus, y: boxVal.leaf.y))\n\
           end\n\
           return out\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n\
           let mut bx = NodeBox(leaf: Leaf(x: {x0}, y: {y0}), scale: {s0})\n\
           bumpBox(edit bx, {delta})\n\
           bx = NodeBox(leaf: Leaf(x: bx.leaf.y, y: bx.leaf.x), scale: bx.scale)\n\
           let mut env = Envelope(pkt: {init_pkt}, tag: {tag})\n\
           env.pkt = transformPkt(env.pkt, {mult})\n\
           let mut acc: Int = 0\n\
           match env.pkt\n\
             case Empty\n\
               acc = -1\n\
             case Single(item)\n\
               acc = item.x * 3 + item.y\n\
             case Wrapped(b2, bonus)\n\
               acc = b2.leaf.x + b2.leaf.y * 2 + b2.scale * 5 + bonus\n\
           end\n\
           return bx.leaf.x * 10 + bx.leaf.y + bx.scale + acc + env.tag\nend\n"
    );
    RichJitCase { seed, source, expected }
}

/// Generates a randomized scalar `edit` module covering `edit x: Int`, `edit d: Decimal`,
/// and `edit a.inner.v` on a nested record (`Ref == JIT == WASM == AOT == C11 == Rust == Swift`).
pub fn generate_scalar_edit_case(rng: &mut Rng, seed: u64) -> RichJitCase {
    let x0 = rng.range_i64(-40, 40);
    let dx = rng.range_i64(-25, 25);
    let dx2 = rng.range_i64(-15, 15);
    let v0 = rng.range_i64(-40, 40);
    let dv = rng.range_i64(-25, 25);
    let tag = rng.range_i64(-30, 30);
    let d0 = rng.range_i64(1, 30);
    let dd = rng.range_i64(1, 20);
    let extra_bump = rng.next_bool();

    let x_final = x0 + dx + if extra_bump { dx2 } else { 0 };
    let v_final = v0 + dv;
    let d_int = (d0 + dd + 1) * 10;
    let expected = x_final + v_final * 3 + tag + d_int;
    let second_call = if extra_bump {
        format!("  bumpInt(edit x, {dx2})\n")
    } else {
        String::new()
    };

    let source = format!(
        "record InnerCell\n  v: Int\nend\n\n\
         record OuterBox\n  inner: InnerCell\n  tag: Int\nend\n\n\
         function bumpInt(edit x: Int, delta: Int) returns Unit\n  effects none\ndo\n\
           x = x + delta\n  return\nend\n\n\
         function bumpDec(edit d: Decimal, step: Decimal) returns Unit\n  effects none\ndo\n\
           d = d + step\n  return\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n\
           let mut x: Int = {x0}\n\
           bumpInt(edit x, {dx})\n\
         {second_call}\
           let mut boxVal = OuterBox(inner: InnerCell(v: {v0}), tag: {tag})\n\
           bumpInt(edit boxVal.inner.v, {dv})\n\
           let mut d: Decimal = {d0}.5\n\
           bumpDec(edit d, {dd}.5)\n\
           let dInt: Int = (d * 10.0) as Int\n\
           return x + boxVal.inner.v * 3 + boxVal.tag + dInt\nend\n"
    );
    RichJitCase { seed, source, expected }
}

/// Generates a rich host SAL module exercising `Decimal128`, nested `Record`/`Choice`,
/// payload `Choice`, exhaustive `match`, narrowing casts, and checked arithmetic.
/// Must succeed on `C`, `Rust`, `JS`, `Swift`, `Kotlin` and fail closed on `ST` and `WGSL`.
pub fn generate_emit_rich_host_case(rng: &mut Rng, seed: u64) -> EmitSupportedCase {
    let cnt = rng.range_i64(1, 100);
    let tag = rng.range_i64(-50, 50);
    let amt_int = rng.range_i64(1, 40);
    let raw = rng.range_i64(-80, 80);
    let delta = rng.range_i64(-25, 25);
    let use_apply = rng.next_bool();

    let bonus = amt_int * 10 + 5;
    let (act_expr, expected) = if use_apply {
        (
            format!("Apply(target: ic, delta: {delta})"),
            bonus + cnt + tag + delta + raw,
        )
    } else {
        ("Noop".to_string(), bonus + cnt + raw)
    };

    let source = format!(
        "unit Money: Decimal\n\n\
         record InnerCount\n  count: UInt8\n  tag: Int\nend\n\n\
         record OrderEnvelope\n  inner: InnerCount\n  amount: Money\nend\n\n\
         choice OrderAction\n  Noop\n  Apply(target: InnerCount, delta: Int)\nend\n\n\
         function evalOrder(env: OrderEnvelope, act: OrderAction, raw: Int) returns Int\n  effects none\ndo\n\
           let narrow: Int8 = raw as Int8\n\
           let a: Decimal = 0.1\n\
           let b: Decimal = 0.2\n\
           let mut bonus: Int = 0\n\
           if (a + b) == 0.3 and (env.amount as Decimal) >= 1.0\n\
             bonus = ((env.amount as Decimal) * 10.0) as Int\n\
           end\n\
           let mut res: Int = -1\n\
           match act\n\
             case Noop\n\
               res = bonus + (env.inner.count as Int) + (narrow as Int)\n\
             case Apply(t, d)\n\
               res = bonus + (t.count as Int) + t.tag + d + (narrow as Int)\n\
           end\n\
           return res\nend\n\n\
         function entry() returns Int\n  effects none\ndo\n\
           let ic = InnerCount(count: {cnt}, tag: {tag})\n\
           let amtD: Decimal = {amt_int}.5\n\
           let env = OrderEnvelope(inner: ic, amount: amtD as Money)\n\
           let act: OrderAction = {act_expr}\n\
           return evalOrder(env, act, {raw})\nend\n"
    );
    EmitSupportedCase { seed, source, expected }
}

pub struct WgslValidCase {
    pub seed: u64,
    pub source: String,
}

/// Generates a pure, acyclic GPU-admissible SAL module using `Float32`, `Int32`, `UInt32`,
/// `Array<Float32, 4>`, nested `record`, `unit` over `Float32`, and `edit` pointer params.
pub fn generate_wgsl_supported_case(rng: &mut Rng, seed: u64) -> WgslValidCase {
    let steps = rng.range_i64(2, 6);
    let bias = rng.range_i64(1, 20);
    let source = format!(
        "unit Meters: Float32\n\n\
         record Vec3\n  x: Float32\n  y: Float32\n  z: Float32\nend\n\n\
         record Transform\n  pos: Vec3\n  scale: Meters\n  lanes: Array<Float32, 4>\nend\n\n\
         function nudgeVec(edit v: Vec3, k: Float32) returns Unit\n  effects none\ndo\n\
           v.x = v.x + k\n  v.y = v.y * k\n  return\nend\n\n\
         function kernelEval(t: Transform, idx: UInt32) returns Float32\n  effects none\ndo\n\
           let mut cur: Vec3 = t.pos\n\
           let s: Float32 = t.scale as Float32\n\
           nudgeVec(edit cur, s)\n\
           let mut i: Int32 = 0\n\
           let mut acc: Float32 = arrayGet(t.lanes, 0) + arrayGet(t.lanes, 1)\n\
           let n: UInt32 = arrayLength(t.lanes) as UInt32\n\
           while i < {steps}\n\
             if idx < n\n\
               acc = acc + cur.x + ({bias} as Float32)\n\
             else\n\
               acc = acc + cur.z\n\
             end\n\
             i = i + 1\n\
           end\n\
           return acc / (n as Float32)\nend\n"
    );
    WgslValidCase { seed, source }
}

pub struct WgslIllegalCase {
    pub label: &'static str,
    pub source: String,
}

/// Generates valid SAL modules that violate GPU/WGSL admissibility rules and must fail closed.
pub fn generate_wgsl_illegal_case(rng: &mut Rng) -> WgslIllegalCase {
    let seed = rng.next_u64();
    let case = crate::gen_wgsl_ast::generate_wgsl_illegal_ast(rng, seed);
    WgslIllegalCase { label: case.label, source: case.source }
}

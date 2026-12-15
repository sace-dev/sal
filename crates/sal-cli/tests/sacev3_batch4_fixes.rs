//! End-to-end regressions for the remaining `sace-v3` field report polish edges:
//! - SAL-2a: `UInt64 -> UInt128` widen + multiply + `&` mask + narrowing cast (`chunkMix64`)
//!   proves `noFault` in the Lean kernel; out-of-range masks / multipliers still fail.
//! - SAL-2b: `orderMidpointValid.noFault` cites `orderMidpoint.noFault` / `orderBump.noFault`
//!   (an `Option<OrderKey>` result) instead of unfolding them again.
//! - SAL-1: `bloomBitExact.«$total»` and the finite-domain law `bloomSingleBit` prove; a
//!   planted off-by-one in `bloomHasBit` does not.
//! - SAL-7: `sal check` accepts multi-word container elements (records, choices, `UInt128`,
//!   arrays) and still rejects `Decimal`, `Own`-holding elements and non-integer keys.

mod backend_parity;

use std::path::Path;
use std::process::{Command, Output};

/// The real `core/tree/chunker.sal::chunkMix64` of `sace-v3`.
const CHUNK_MIX: &str = "function chunkMix64(x: UInt64) returns UInt64 effects none
do
  let mask: UInt128 = 18446744073709551615
  let z = (x as UInt128 + 11400714819323198485 & mask) as UInt64
  let a = ((z ^ z >> 30) as UInt128 * 13787848793156543929 & mask) as UInt64
  let b = ((a ^ a >> 27) as UInt128 * 10723151780598845931 & mask) as UInt64
  return b ^ b >> 31
end

function widePair(x: UInt64, y: UInt64) returns UInt64 effects none
do
  let m: UInt128 = 18446744073709551615
  return ((x as UInt128) * (y as UInt128) & m) as UInt64
end
";

/// `core/model/{types,ids}.sal` of `sace-v3`: the order keys and their midpoint.
const ORDER: &str = r#"record OrderKey
  major: UInt64
  minor: UInt64
end

choice OrderCmp
  Less
  Equal
  Greater
end

function orderWordCompare(a: UInt64, b: UInt64) returns OrderCmp effects none
do
  if a < b
    return Less
  else if a > b
    return Greater
  end
  return Equal
end

function orderKey(major: UInt64, minor: UInt64) returns OrderKey effects none
do
  return OrderKey(major: major, minor: minor)
end

function orderEq(a: OrderKey, b: OrderKey) returns Bool effects none
do
  return a.major == b.major and a.minor == b.minor
end

function orderCompare(a: OrderKey, b: OrderKey) returns OrderCmp effects none
do
  if a.major != b.major
    return orderWordCompare(a.major, b.major)
  end
  return orderWordCompare(a.minor, b.minor)
end

function orderBump(k: OrderKey) returns Option<OrderKey> effects none
do
  if k.minor < 18446744073709551615
    return Some(orderKey(k.major, k.minor + 1))
  else if k.major < 18446744073709551615
    return Some(orderKey(k.major + 1, 0))
  end
  return None
end

function orderAfter(k: OrderKey) returns Option<OrderKey> effects none
do
  if k.major == 18446744073709551615
    return orderBump(k)
  end
  return Some(orderKey(k.major + 1, 0))
end

function orderMidpoint(a: OrderKey, b: OrderKey) returns Option<OrderKey> effects none
do
  if orderCompare(a, b) != Less
    return None
  end
  let gap = b.major - a.major
  let high = a.major + gap / 2
  let low = a.minor / 2 + b.minor / 2 + a.minor % 2 * (b.minor % 2)
  let half: UInt64 = 9223372036854775808
  let mut mid = orderKey(high, low)
  if gap % 2 == 1
    if low >= half
      mid = orderKey(high + 1, low - half)
    else
      mid = orderKey(high, low + half)
    end
  end
  if orderEq(a, mid)
    return None
  end
  return Some(mid)
end

function orderMidpointValid(a: OrderKey, b: OrderKey) returns Bool effects none
do
  match orderMidpoint(a, b)
    case Some(m)
      return orderCompare(a, m) == Less and orderCompare(m, b) == Less
    case None
      return orderCompare(a, b) != Less or orderBump(a) == Some(b)
  end
end
"#;

/// `core/tree/fold.sal` of `sace-v3`: one bit set in an empty 256-bit Bloom filter.
const BLOOM: &str = r#"record Bloom256
  w0: UInt64
  w1: UInt64
  w2: UInt64
  w3: UInt64
end

function bloomEmpty() returns Bloom256 effects none
do
  return Bloom256(w0: 0, w1: 0, w2: 0, w3: 0)
end

function bloomSetBit(b: Bloom256, bitIndex: UInt8) returns Bloom256 effects none
do
  let mask: UInt64 = 1 << (bitIndex & 63) as UInt32
  let mut out = b
  if bitIndex < 64
    out.w0 = b.w0 | mask
  else if bitIndex < 128
    out.w1 = b.w1 | mask
  else if bitIndex < 192
    out.w2 = b.w2 | mask
  else
    out.w3 = b.w3 | mask
  end
  return out
end

function bloomHasBit(b: Bloom256, bitIndex: UInt8) returns Bool effects none
do
  let mask: UInt64 = 1 << (bitIndex & 63) as UInt32
  if bitIndex < 64
    return b.w0 & mask != 0
  else if bitIndex < 128
    return b.w1 & mask != 0
  else if bitIndex < 192
    return b.w2 & mask != 0
  end
  return b.w3 & mask != 0
end

function bloomBitExact(index: UInt8) returns Bool effects none
do
  let bits = bloomSetBit(bloomEmpty(), index)
  for i in 0..256
    let probe = i as UInt8
    if bloomHasBit(bits, probe) != (index == probe)
      return false
    end
  end
  return true
end

law bloomSingleBit(index: UInt8)
  ensures bloomBitExact(index)
end
"#;

fn sal(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).output().expect("run sal")
}

fn text(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

/// `sal emit lean --prove=kernel --entry <entry>` of `src`, with the generated Lean.
fn prove(dir: &Path, tag: &str, src: &str, entry: &str) -> (Output, String) {
    std::fs::write(dir.join(format!("{tag}.sal")), src).expect("write source");
    let out = sal(dir, &["emit", "lean", "--prove=kernel", "--entry", entry, "-o", &format!("{tag}.lean"), &format!("{tag}.sal")]);
    (out, std::fs::read_to_string(dir.join(format!("{tag}.lean"))).unwrap_or_default())
}

#[test]
fn sal2a_widened_u128_mul_mask_cast_proves_and_overflow_variants_fail() {
    if !backend_parity::lean_available() {
        return;
    }
    let dir = backend_parity::temp_dir("sal2a-wide");
    let (out, lean) = prove(&dir, "mix", CHUNK_MIX, "chunkMix64");
    assert!(out.status.success(), "{}", text(&out));
    assert!(!lean.contains("sorry") && !lean.contains("native_decide"), "{lean}");
    let (out, _) = prove(&dir, "pair", CHUNK_MIX, "widePair");
    assert!(out.status.success(), "{}", text(&out));
    let wrap = |body: &str| format!("function f(x: UInt64) returns UInt64 effects none\ndo\n{body}end\n");
    for (tag, body) in [
        ("mask_2_64", "  let mask: UInt128 = 18446744073709551616\n  return (x as UInt128 * 18446744073709551615 & mask) as UInt64\n"),
        ("no_mask", "  return (x as UInt128 * 18446744073709551616) as UInt64\n"),
        ("mul_2_64_plus_2", "  let mask: UInt128 = 18446744073709551615\n  return (x as UInt128 * 18446744073709551618 & mask) as UInt64\n"),
        ("mask_u32_cast", "  let mask: UInt128 = 18446744073709551615\n  return ((x as UInt128 + 1 & mask) as UInt32) as UInt64\n"),
    ] {
        let (bad, _) = prove(&dir, tag, &wrap(body), "f");
        assert!(!bad.status.success(), "{tag} must not prove: {}", text(&bad));
    }
    let add = "function f(x: UInt64) returns UInt128 effects none\ndo\n  return x as UInt128 + 340282366920938463444927863358058659841\nend\n";
    let (bad, _) = prove(&dir, "add_overflow", add, "f");
    assert!(!bad.status.success(), "add_overflow must not prove: {}", text(&bad));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal2b_option_record_helpers_get_modular_no_fault_rules() {
    if !backend_parity::lean_available() {
        return;
    }
    let dir = backend_parity::temp_dir("sal2b-order");
    let (out, lean) = prove(&dir, "order", ORDER, "orderMidpointValid");
    assert!(out.status.success(), "{}", text(&out));
    for cited in ["«$safe» := «$SalProof».orderMidpoint.noFault", "«$safe» := «$SalProof».orderBump.noFault"] {
        assert!(lean.contains(cited), "orderMidpointValid.noFault must cite `{cited}`:\n{lean}");
    }
    // Without the ordering guard `b.major - a.major` can underflow: no rule may hide it.
    let unguarded = ORDER.replacen("  if orderCompare(a, b) != Less\n    return None\n  end\n", "", 1);
    let (bad, _) = prove(&dir, "unguarded", &unguarded, "orderMidpointValid");
    assert!(!bad.status.success(), "unguarded midpoint must not prove: {}", text(&bad));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal1_bloom_single_bit_proves_over_the_finite_uint8_domain() {
    if !backend_parity::lean_available() {
        return;
    }
    let dir = backend_parity::temp_dir("sal1-bloom");
    let (out, lean) = prove(&dir, "bloom", BLOOM, "bloomSingleBit");
    assert!(out.status.success(), "{}", text(&out));
    assert!(text(&out).contains("proved 4 theorem(s)"), "{}", text(&out));
    assert!(lean.contains("decide +kernel") && !lean.contains("native_decide") && !lean.contains("sorry"), "{lean}");
    // Laws over wider domains never get the finite-domain fallback.
    let wide = format!("{BLOOM}\nlaw wideSelf(i: UInt16)\n  ensures i == i\nend\n");
    std::fs::write(dir.join("wide.sal"), wide).expect("write wide");
    let emitted = sal(&dir, &["emit", "lean", "--entry", "wideSelf", "wide.sal"]);
    assert!(emitted.status.success() && !text(&emitted).contains("decide +kernel"), "{}", text(&emitted));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal1_bloom_off_by_one_does_not_prove() {
    if !backend_parity::lean_available() {
        return;
    }
    let dir = backend_parity::temp_dir("sal1-bloom-bad");
    let bad_src = BLOOM.replacen("else if bitIndex < 192\n    return b.w2", "else if bitIndex < 191\n    return b.w2", 1);
    let (bad, _) = prove(&dir, "bad", &bad_src, "bloomSingleBit");
    assert!(!bad.status.success(), "bloomHasBit off-by-one must not prove: {}", text(&bad));
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal7_sal_check_accepts_multiword_elements_and_rejects_unstorable_ones() {
    let dir = backend_parity::temp_dir("sal7-check");
    let node = "record Node\n  a: UInt64\n  b: UInt64\nend\nrecord WithOwn\n  b: Own<Node>\nend\n";
    let f = |body: &str| format!("{node}function f() returns Int effects [alloc]\n{body}end\n");
    let rejected = [
        ("list_decimal", f("  let xs: List<Decimal> = listNew()\n  return listLength(xs)\n"), "frame-scoped"),
        ("queue_decimal", f("  let q: Queue<Decimal> = queueNew()\n  return queueLength(q)\n"), "frame-scoped"),
        ("map_string_key", f("  let m: Map<String, Int> = mapNew()\n  return mapLength(m)\n"), "map keys and set elements"),
        ("set_float", f("  let s: Set<Float64> = setNew()\n  return setLength(s)\n"), "map keys and set elements"),
        ("set_string", f("  let s: Set<String> = setNew()\n  return setLength(s)\n"), "map keys and set elements"),
        ("list_record_own", f("  let xs: List<WithOwn> = listNew()\n  return listLength(xs)\n"), "escape scope-based drops"),
        ("field", format!("{node}record Holder\n  xs: List<Decimal>\nend\n"), "frame-scoped"),
        ("param", format!("{node}function f(xs: Set<Float64>) returns Int\n  return setLength(xs)\nend\n"), "map keys and set elements"),
    ];
    for (tag, src, needle) in &rejected {
        std::fs::write(dir.join(format!("{tag}.sal")), src).expect("write");
        let out = sal(&dir, &["check", &format!("{tag}.sal")]);
        assert!(!out.status.success(), "{tag}: `sal check` must reject:\n{src}");
        assert!(text(&out).contains(needle), "{tag}: expected `{needle}` in {}", text(&out));
    }
    let ok = format!("{node}unit Meters: Int\nrecord Holder\n  xs: List<Node>\nend\nchoice Mode\n  Off\n  On(level: UInt128)\nend\n\
function g<a>(x: a) returns List<a> effects [alloc]\n  let xs: List<a> = listNew()\n  listPush(xs, x)\n  return xs\nend\n\
function h(xs: List<Node>) returns Int\n  return listLength(xs)\nend\n\
function f() returns Int effects [alloc]\n  let xs: List<Meters> = listNew()\n  let m: Map<UInt32, String> = mapNew()\n  let s: Set<Bool> = setNew()\n\
  let q = queueNew<Secret<UInt64>>()\n  let p = poolNew<Node>()\n  let ns: List<Node> = listNew()\n  let qo: Queue<Option<Int>> = queueNew()\n\
  let ma: Map<Int, Array<Int, 2>> = mapNew()\n  let wide = setNew<UInt128>()\n  let mn: Map<UInt128, Node> = mapNew()\n  let qm: Queue<Mode> = queueNew()\n\
  return listLength(xs) + mapLength(m) + setLength(s) + queueLength(q) + listLength(g<Int32>(1)) + poolLength(p) + h(ns) \
+ queueLength(qo) + mapLength(ma) + setLength(wide) + mapLength(mn) + queueLength(qm)\nend\n");
    std::fs::write(dir.join("ok.sal"), &ok).expect("write ok");
    let out = sal(&dir, &["check", "ok.sal"]);
    assert!(out.status.success(), "{}", text(&out));
    // The reference interpreter's checker stays permissive; the native entry point does not.
    let module = sal_core::parse_module(&rejected[0].1).expect("parse");
    assert!(sal_core::check_module(&module).is_ok(), "interpreter checker must keep accepting `List<Decimal>`");
    let err = sal_core::check_module_native(&module).expect_err("native checker must reject `List<Decimal>`");
    assert!(format!("{err:?}").contains("frame-scoped"), "{err:?}");
    let _ = std::fs::remove_dir_all(dir);
}

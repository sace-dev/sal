//! End-to-end regressions for Batch 3 of the sace-v3 field report:
//! SAL-2 (Lean 4 bitwise/midpoint/mask tactics + modular hash chains) and
//! SAL-5 (scoped `defer` for linear `must record` + `try` early returns).

mod backend_parity;

use std::process::Command;

const SAL2_MIDPOINT_AND_BITS: &str = r#"
choice OrderCmp
  Less
  Equal
  Greater
end

record OrderKey
  major: UInt64
  minor: UInt64
end

function midDiv(a: UInt64, b: UInt64) returns UInt64
  requires a < b
  ensures result >= a and result <= b
  return a + (b - a) / 2
end

function midShr(a: UInt64, b: UInt64) returns UInt64
  requires a < b
  ensures result >= a and result <= b
  return a + ((b - a) >> 1)
end

function midBitwise(a: UInt64, b: UInt64) returns UInt64
  ensures result <= (a | b)
  return (a & b) + ((a ^ b) >> 1)
end

function orderWordCompare(a: UInt64, b: UInt64) returns OrderCmp
  if a < b
    return Less
  else if a > b
    return Greater
  end
  return Equal
end

function orderCompare(a: OrderKey, b: OrderKey) returns OrderCmp
  if a.major != b.major
    return orderWordCompare(a.major, b.major)
  end
  return orderWordCompare(a.minor, b.minor)
end

function orderMidpoint(a: OrderKey, b: OrderKey) returns Option<OrderKey>
  if orderCompare(a, b) != Less
    return None
  end
  let gap = b.major - a.major
  let high = a.major + (gap >> 1)
  let low = (a.minor & b.minor) + ((a.minor ^ b.minor) >> 1)
  var mid = OrderKey(major: high, minor: low)
  let half: UInt64 = 9223372036854775808
  if (gap & 1) == 1
    if low >= half
      mid = OrderKey(major: high + 1, minor: low - half)
    else
      mid = OrderKey(major: high, minor: low + half)
    end
  end
  if mid.major == a.major and mid.minor == a.minor
    return None
  end
  return Some(mid)
end

function chunkMix64(h: UInt64, x: UInt64) returns UInt64
  var z = wrappingAdd(h ^ x, 0x9E3779B97F4A7C15)
  z = wrappingMul(z ^ (z >> 30), 0xBF58476D1CE4E5B9)
  z = wrappingMul(z ^ (z >> 27), 0x94D049BB133111EB)
  return z ^ (z >> 31)
end

function foldMix(acc: UInt64, w: UInt64, salt: UInt64) returns UInt64
  let r = (salt & 15) | 1
  let m = (w << r) | (w >> (64 - r))
  return chunkMix64(wrappingAdd(acc, m), w ^ salt)
end

function bloomSetBit(word: UInt64, k: UInt64) returns UInt64
  ensures (result & (1 << (k & 63))) == (1 << (k & 63))
  return word | (1 << (k & 63))
end

function prollyBoundaryMask(bits: UInt64) returns UInt64
  requires bits < 64
  return (1 << bits) - 1
end

function foldLeafHash(seed: UInt64, a: UInt64, b: UInt64, c: UInt64, d: UInt64) returns UInt64
  let h1 = chunkMix64(seed, a)
  let h2 = chunkMix64(h1, b)
  let h3 = foldMix(h2, c, 7)
  let h4 = foldMix(h3, d, 13)
  let h5 = chunkMix64(h4, h1 ^ h2)
  let h6 = foldMix(h5, h3 ^ h4, 29)
  let h7 = chunkMix64(h6, h5)
  let h8 = chunkMix64(h7, h6)
  let b1 = bloomSetBit(h8, seed)
  let mask = prollyBoundaryMask(h8 & 63)
  return b1 & mask
end

test "sal2 runtime sanity"
  let maxU: UInt64 = 18446744073709551615
  assertEq(midDiv(maxU - 2, maxU), maxU - 1)
  assertEq(midShr(maxU - 2, maxU), maxU - 1)
  assertEq(midBitwise(maxU - 2, maxU), maxU - 1)
  assertEq(prollyBoundaryMask(8), 255)
  assertEq((bloomSetBit(0, 67) >> 3) & 1, 1)
  assert(isSome(orderMidpoint(OrderKey(major: 1, minor: 10), OrderKey(major: 3, minor: 20))))
end
"#;

#[test]
fn sal2_lean_bitwise_midpoint_and_modular_hash_chain() {
    backend_parity::checked(SAL2_MIDPOINT_AND_BITS);
    let dir = backend_parity::temp_dir("sal2-lean");
    let src_path = dir.join("ok.sal");
    std::fs::write(&src_path, SAL2_MIDPOINT_AND_BITS).expect("write ok.sal");

    let t = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["test", "ok.sal"])
        .output()
        .expect("sal test");
    assert!(t.status.success(), "{}{}", String::from_utf8_lossy(&t.stdout), String::from_utf8_lossy(&t.stderr));

    if backend_parity::lean_available() {
        let lean_out = Command::new(env!("CARGO_BIN_EXE_sal"))
            .current_dir(&dir)
            .args(["emit", "lean", "--prove=kernel", "-o", "ok.lean", "ok.sal"])
            .output()
            .expect("sal emit lean --prove=kernel");
        assert!(
            lean_out.status.success(),
            "{}{}",
            String::from_utf8_lossy(&lean_out.stdout),
            String::from_utf8_lossy(&lean_out.stderr)
        );
        let generated = std::fs::read_to_string(dir.join("ok.lean")).expect("read ok.lean");
        assert!(!generated.contains("sorry"), "unexpected sorry in ok.lean");
        assert!(generated.contains("have «$call"), "expected modular helper proof rules in:\n{generated}");

        // Quantified caller of no-ensures Int helpers (pure and check-bearing) must still prove.
        let quant_src = "\
function idInt(n: Int) returns Int\n  return n\nend\n\
function subOne(n: Int) returns Int\n  if n > 0\n    return n - 1\n  end\n  return 0\nend\n\
function caller(s: Slice<Int>, n: Int) returns Int\n\
  requires 0 < n and n <= sliceLength(s)\n\
  requires forall k in 0..n => 0 <= sliceGet(s, k) and sliceGet(s, k) < 100\n\
  ensures 0 <= result and result < 100\n\
  let m = idInt(n)\n\
  return sliceGet(s, subOne(m))\n\
end\n";
        let qpath = dir.join("quant_helper.sal");
        std::fs::write(&qpath, quant_src).expect("write quant_helper");
        let qlean = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
            .args(["emit", "lean", "--prove=kernel", "-o", "quant_helper.lean", "quant_helper.sal"]).output().expect("qlean");
        assert!(qlean.status.success(), "{}{}", String::from_utf8_lossy(&qlean.stdout), String::from_utf8_lossy(&qlean.stderr));
        let qprove = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
            .args(["prove", "--solver", "rust", "--lean", "--no-cache", "quant_helper.sal"]).output().expect("qprove");
        assert!(qprove.status.success(), "{}{}", String::from_utf8_lossy(&qprove.stdout), String::from_utf8_lossy(&qprove.stderr));

        // Negative cases: unguarded subtraction / unguarded shift count must fail kernel proof.
        for (tag, bad_src) in [
            (
                "bad_mid",
                "function badMid(a: UInt64, b: UInt64) returns UInt64\n  return a + (b - a) / 2\nend\n",
            ),
            (
                "bad_mask",
                "function badMask(bits: UInt64) returns UInt64\n  return (1 << bits) - 1\nend\n",
            ),
            (
                "bad_bloom",
                "function badBloom(word: UInt64, k: UInt64) returns UInt64\n  ensures (result & (1 << (k & 63))) == 0\n  return word | (1 << (k & 63))\nend\n",
            ),
        ] {
            let p = dir.join(format!("{tag}.sal"));
            std::fs::write(&p, bad_src).expect("write bad");
            let bad = Command::new(env!("CARGO_BIN_EXE_sal"))
                .current_dir(&dir)
                .args(["emit", "lean", "--prove=kernel", &format!("{tag}.sal")])
                .output()
                .expect("bad lean");
            assert!(!bad.status.success(), "{tag} must not prove in Lean kernel");
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

const SAL5_DEFER_SRC: &str = r#"
must record CodecWriter
  pos: Int
end
record Cell
  v: Int
end
choice KwMode
  guard(switch: Int)
  defer
end
function writeStep(edit w: CodecWriter, step: Int, fail: Bool) returns Result<Int, Int>
  requires w.pos >= 0 and step >= 0
  ensures w.pos >= old(w.pos)
  if fail
    return Err(w.pos + 100)
  end
  w.pos = w.pos + step
  return Ok(w.pos)
end
function codecRun(failSecond: Bool) returns Result<Int, Int>
  var w = CodecWriter(pos: 0)
  defer let CodecWriter(pos: _) = take w
  let _ = try writeStep(edit w, 4, false)
  let n = try writeStep(edit w, 8, failSecond)
  return Ok(n)
end
function okCodec() returns Int
  match codecRun(false)
    case Ok(n)
      return n
    case Err(e)
      return e
  end
end
function errCodec() returns Int
  match codecRun(true)
    case Ok(n)
      return n
    case Err(e)
      return e
  end
end
function lifoHelper(edit log: Cell) returns Result<Int, Int>
  defer log.v = log.v * 10 + 1
  defer log.v = log.v * 10 + 2
  for i in 0..3
    var inner = CodecWriter(pos: i)
    defer let CodecWriter(pos: _) = take inner
    defer log.v = log.v * 10 + 7
    if i == 0
      continue
    end
    defer log.v = log.v * 10 + 8
    if i == 2
      break
    end
    log.v = log.v * 10 + 5
  end
  let fail: Result<Int, Int> = Err(1)
  let _ = try fail
  return Ok(0)
end
function lifoFlow() returns Int
  var log = Cell(v: 0)
  let _ = lifoHelper(edit log)
  return log.v
end
function returnEvalOrderHelper(edit out: Cell) returns Int
  var x = 10
  defer out.v = x * 2
  defer x = 33
  return x + 1
end
function returnEvalOrder() returns Int
  var out = Cell(v: 0)
  let r = returnEvalOrderHelper(edit out)
  return r * 100 + out.v
end
function kwCompat() returns Int
  let m = KwMode::defer
  match m
    case KwMode::guard(v)
      return v
    case KwMode::defer
      return 42
  end
end
test "sal5 defer semantics"
  assertEq(okCodec(), 12)
  assertEq(errCodec(), 104)
  assertEq(lifoFlow(), 75878721)
  assertEq(returnEvalOrder(), 1166)
  assertEq(kwCompat(), 42)
end
"#;

#[test]
fn sal5_scoped_defer_codec_writer_and_semantics() {
    let cases = [
        ("okCodec", vec![], 12),
        ("errCodec", vec![], 104),
        ("lifoFlow", vec![], 75878721),
        ("returnEvalOrder", vec![], 1166),
        ("kwCompat", vec![], 42),
    ];
    backend_parity::run_all_backends("sal5-defer", SAL5_DEFER_SRC, &cases);
    let parsed = sal_core::parse_module(SAL5_DEFER_SRC).expect("parse");
    let formatted = sal_core::pretty_print_module(&parsed);
    assert!(formatted.contains("defer let CodecWriter(pos: _) = take w"), "{formatted}");
    assert!(formatted.contains("defer log.v = log.v * 10 + 1"), "{formatted}");
    backend_parity::checked(&formatted);

    let dir = backend_parity::temp_dir("sal5-cli");
    std::fs::write(dir.join("defer.sal"), SAL5_DEFER_SRC).expect("write");
    for args in [
        &["check", "defer.sal"][..],
        &["test", "defer.sal"],
        &["emit", "c", "defer.sal"],
        &["emit", "rust", "defer.sal"],
        &["emit", "js", "defer.sal"],
    ] {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("sal");
        assert!(out.status.success(), "{args:?}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        if args[1] == "js" && Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let js = dir.join("check.mjs");
            let mut body = String::from_utf8_lossy(&out.stdout).into_owned();
            body.push_str("\nif (okCodec() !== 12n || errCodec() !== 104n || lifoFlow() !== 75878721n || returnEvalOrder() !== 1166n || kwCompat() !== 42n) process.exit(1);\n");
            std::fs::write(&js, body).expect("js");
            assert!(Command::new("node").arg(&js).status().expect("node").success());
        }
    }
    if backend_parity::lean_available() {
        let lean_src = "must record W\n  pos: Int\nend\nfunction bump(edit w: W) returns Result<Int, Int>\n  requires w.pos >= 0 and w.pos < 100\n  w.pos = w.pos + 1\n  return Ok(w.pos)\nend\nfunction entry(ok: Bool) returns Result<Int, Int>\n  var w = W(pos: 0)\n  defer let W(pos: _) = take w\n  if not ok\n    let fail: Result<Int, Int> = Err(9)
    let _ = try fail\n  end\n  return bump(edit w)\nend\n";
        std::fs::write(dir.join("lean_ok.sal"), lean_src).expect("lean_ok");
        let lean = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir)
            .args(["emit", "lean", "--prove=kernel", "-o", "lean_ok.lean", "lean_ok.sal"]).output().expect("lean");
        assert!(lean.status.success(), "{}{}", String::from_utf8_lossy(&lean.stdout), String::from_utf8_lossy(&lean.stderr));
        assert!(!std::fs::read_to_string(dir.join("lean_ok.lean")).expect("read").contains("sorry"));
    }
    for bad in [
        "must record W\n  pos: Int\nend\nfunction f() returns Result<Int, Int>\n  var w = W(pos: 0)\n  defer let W(pos: _) = take w\n  let W(pos: p) = take w\n  return Ok(p)\nend\n",
        "must record W\n  pos: Int\nend\nfunction f() returns Int\n  var w = W(pos: 0)\n  defer let W(pos: _) = take w\n  defer let W(pos: _) = take w\n  return 0\nend\n",
        "function f() returns Int\n  defer return 1\n  return 0\nend\n",
        "function f() returns Int\n  for i in 0..2\n    defer break\n  end\n  return 0\nend\n",
        "function f() returns Result<Int, Int>\n  defer let _ = try Ok(1)\n  return Ok(0)\nend\n",
        "function f() returns Int\n  defer defer return 1\n  return 0\nend\n",
        "must record W\n  pos: Int\nend\nfunction f(take w: W) returns Int\n  for i in 0..2\n    defer let W(pos: _) = take w\n  end\n  let W(pos: p) = take w\n  return p\nend\n",
        "must record W\n  pos: Int\nend\nfunction f() returns Result<Int, Int>\n  var w = W(pos: 0)\n  let _ = try Err(1)\n  let W(pos: p) = take w\n  return Ok(p)\nend\n",
    ] {
        let m = sal_core::parse_module(bad).expect("bad parse");
        assert!(sal_core::check_module(&m).is_err(), "expected checker rejection for:\n{bad}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

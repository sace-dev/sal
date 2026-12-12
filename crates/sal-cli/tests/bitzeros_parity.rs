//! Native, WASM and Lean parity for exact-width, total zero counts.

mod backend_parity;

use backend_parity::{Case, run_all_backends};

const SRC: &str = "
function scanInt8(x: Int) returns Int
  let v = x as Int8
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanInt16(x: Int) returns Int
  let v = x as Int16
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanInt32(x: Int) returns Int
  let v = x as Int32
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanInt64(x: Int) returns Int
  let v = x as Int64
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanUInt8(x: Int) returns Int
  let v = x as UInt8
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanUInt16(x: Int) returns Int
  let v = x as UInt16
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanUInt32(x: Int) returns Int
  let v = x as UInt32
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanUInt64(x: Int) returns Int
  let v = x as UInt64
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function scanNot(x: Int) returns Int
  let v = ~(x as UInt64)
  return leadingZeros(v) * 100 + trailingZeros(v)
end
function heightCeiling(x: Int) returns Int
  let len = x as UInt64
  return 64 - leadingZeros(len)
end
function folded() returns Int
  return leadingZeros(1 as Int8) * 100 + trailingZeros(0 as UInt16)
end
";

fn signed_edges(bits: u32) -> Vec<i64> {
    let min = i64::MIN >> (64 - bits);
    let max = !min;
    let alt = 0x5555_5555_5555_5555_i64 & max;
    let mut v = vec![0, 1, -1, min, max, alt, -alt - 1, 2, 1 << (bits - 2), -(1 << (bits - 2))];
    v.dedup();
    v
}

fn unsigned_edges(bits: u32) -> Vec<i64> {
    let max = if bits == 64 { i64::MAX } else { (1i64 << bits) - 1 };
    let alt = 0x5555_5555_5555_5555_i64 & max;
    vec![0, 1, max, alt, max ^ alt, 1 << (bits - 1).min(62), 2, 1 << (bits / 2)]
}

fn reference(x: i64, bits: u32) -> i64 {
    let u = x.cast_unsigned() & (u64::MAX >> (64 - bits));
    let leading = u.leading_zeros() - (64 - bits);
    i64::from(100 * leading + u.trailing_zeros().min(bits))
}

fn cases() -> Vec<Case> {
    let mut out = Vec::new();
    for (name, bits) in [("scanInt8", 8), ("scanInt16", 16), ("scanInt32", 32), ("scanInt64", 64)] {
        out.extend(signed_edges(bits).into_iter().map(|v| (name, vec![v], reference(v, bits))));
    }
    for (name, bits) in [("scanUInt8", 8), ("scanUInt16", 16), ("scanUInt32", 32), ("scanUInt64", 64)] {
        out.extend(unsigned_edges(bits).into_iter().map(|v| (name, vec![v], reference(v, bits))));
    }
    for x in [0, 1, 2, 3, 4, 1024, i64::MAX] {
        out.push(("scanNot", vec![x], reference(!x, 64)));
        out.push(("heightCeiling", vec![x], i64::from(64 - x.leading_zeros())));
    }
    out.push(("folded", vec![], 716));
    out
}

#[test]
fn exact_width_counts_on_every_backend() {
    let report = run_all_backends("bitzeros", SRC, &cases());
    for ir in [&report.ir_o3, &report.ir_oz].into_iter().filter(|ir| !ir.is_empty()) {
        for op in ["ctlz", "cttz"] {
            for w in ["i8", "i16", "i32", "i64"] {
                let call = format!("call {w} @\"llvm.{op}.{w}\"");
                let mut calls = ir.lines().filter(|line| line.contains(&call)).peekable();
                assert!(calls.peek().is_some(), "missing {call}");
                assert!(calls.all(|line| line.contains(", i1 false)")), "{call} must be defined at zero");
            }
        }
    }
}

#[test]
fn only_one_integer_argument_is_accepted() {
    for op in ["leadingZeros", "trailingZeros"] {
        for args in ["", "x, 1", "1, 2", "x", "1.25", "\"hello\"", "r"] {
            let src = format!("record R\n  a: Int\nend\nfunction f(x: Bool, r: R) returns Int\n  return {op}({args})\nend\n");
            let module = sal_core::parse_module(&src).expect("parse");
            let err = sal_core::check_module(&module).expect_err(&src);
            assert!(format!("{err:?}").contains(op), "{err:?}");
        }
    }
}

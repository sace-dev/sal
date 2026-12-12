mod backend_parity;

#[test]
fn integer_extrema() {
    let invalid = "function wrong() returns Result<Int, Int>\n return Ok()\nend\n";
    assert!(sal_core::check_module(&sal_core::parse_module(invalid).expect("parse")).is_err());
    for call in ["min(a, b)", "max(true, false)", "min(1)"] {
        let src = format!("function invalid(a: Int, b: UInt32) returns Int\n return {call}\nend\n");
        assert!(sal_core::check_module(&sal_core::parse_module(&src).expect("parse")).is_err());
    }
    backend_parity::run_all_backends("extrema", r"
function outcome(x: Int) returns Result<Unit, Int>
 if x == 0
  return Ok()
 end
 return Err(42)
end
function statusCode(x: Int) returns Int
 match outcome(x)
 case Ok(v)
  return 0
 case Err(e)
  return e
 end
end
function lower(a: Int, b: Int) returns Int
 return min(a, b)
end
function upper(a: Int, b: Int) returns Int
 return max(a, b)
end
function narrow(x: Int) returns Int
 let y: Int8 = x as Int8
 return min(0, y) as Int + max(y, -1) as Int
end
function widths(x: Int) returns Int
 let a: UInt8 = x as UInt8
 let b: UInt16 = x as UInt16
 let c: UInt32 = x as UInt32
 let d: Int16 = x as Int16
 let e: Int32 = x as Int32
 let f: Int64 = x
 return min(a, 1) as Int + max(b, 3) as Int + min(c, 4) as Int + max(d, 5) as Int + min(e, 6) as Int + max(f, 7)
end
function unsignedBounds() returns Int
 let u: UInt64 = 18446744073709551615
 if max(0, u) == u and min(u, 0) == 0
  return 1
 end
 return 0
end
", &[
        ("statusCode", vec![0], 0), ("statusCode", vec![1], 42),
        ("lower", vec![-1, 0], -1), ("upper", vec![0, -1], 0),
        ("upper", vec![i64::MAX, -1], i64::MAX),
        ("narrow", vec![-128], -129), ("narrow", vec![0], 0),
        ("widths", vec![2], 20),
        ("unsignedBounds", vec![], 1),
    ]);
}

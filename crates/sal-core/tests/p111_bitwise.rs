mod common;

use sal_core::{BinOp, Expr, UnaryOp, parse_module, pretty_print_module};

#[test]
fn precedence_follows_shift_and_or_xor_ladder() {
    // `a | b ^ c & d << 1 + 2 == e` parses as `(a | (b ^ (c & (d << (1 + 2))))) == e`.
    let e = common::returned_expr(
        "function f(a: Int, b: Int, c: Int, d: Int, e: Int) returns Bool\n  return a | b ^ c & d << 1 + 2 == e\nend\n",
    );
    let Expr::Binary { op: BinOp::Eq, lhs, .. } = e else { panic!("top must be ==") };
    let Expr::Binary { op: BinOp::BitOr, rhs: xor, .. } = *lhs else { panic!("then |") };
    let Expr::Binary { op: BinOp::BitXor, rhs: and, .. } = *xor else { panic!("then ^") };
    let Expr::Binary { op: BinOp::BitAnd, rhs: shl, .. } = *and else { panic!("then &") };
    let Expr::Binary { op: BinOp::Shl, rhs: add, .. } = *shl else { panic!("then <<") };
    assert!(matches!(*add, Expr::Binary { op: BinOp::Add, .. }));
    let e = common::returned_expr("function g(x: Int) returns Int\n  return ~x * 2\nend\n");
    let Expr::Binary { op: BinOp::Mul, lhs, .. } = e else { panic!("`~` binds tighter than `*`") };
    assert!(matches!(*lhs, Expr::Unary { op: UnaryOp::BitNot, .. }));
}

#[test]
fn bitwise_pretty_print_roundtrips() {
    let src = "function f(a: UInt32, b: UInt32) returns UInt32\n  let mixed = (a | b) & ~(a ^ b)\n  let shifted = (a << 3) >> (b & 7)\n  let ordered = a & b == b\n  return rotateLeft(mixed, 5) | rotateRight(shifted, 3 as UInt32)\nend\n";
    common::check_ok(src);
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    assert!(printed.contains("(a | b) & ~(a ^ b)"), "{printed}");
    let reparsed = parse_module(&printed).expect("reparse");
    assert_eq!(pretty_print_module(&reparsed), printed);
    common::check_ok(&printed);
}

#[test]
fn bitwise_requires_integer_operands() {
    common::check_ok("function f(x: Int8, y: Int8) returns Int8\n  return (x & y) | (x ^ ~y)\nend\n");
    common::check_ok("function f(x: UInt64) returns UInt64\n  return x >> 63\nend\n");
    common::check_ok("function f() returns UInt8\n  let mask: UInt8 = 0xF0 | 0x0F\n  return mask\nend\n");
    common::check_err("function f(x: Float) returns Float\n  return x & x\nend\n", "requires integer operands");
    common::check_err("function f(x: Decimal) returns Decimal\n  return x | x\nend\n", "requires integer operands");
    common::check_err("function f(x: Bool) returns Bool\n  return x ^ x\nend\n", "requires integer operands");
    common::check_err("function f(x: String) returns String\n  return x << 1\nend\n", "requires integer operands");
    common::check_err("function f(x: Float) returns Float\n  return ~x\nend\n", "`~` requires an integer operand");
    common::check_err("function f(x: Int8, y: Int16) returns Int8\n  return x & y\nend\n", "mismatched types");
    common::check_err(
        "unit Mask: Int\nfunction f(x: Mask) returns Mask\n  return x & x\nend\n",
        "requires integer operands",
    );
}

#[test]
fn shift_and_rotate_counts_match_width_or_uint32() {
    common::check_ok("function f(x: Int16, n: UInt32) returns Int16\n  return x << n\nend\n");
    common::check_ok("function f(x: Int16, n: Int16) returns Int16\n  return rotateRight(x, n)\nend\n");
    common::check_err("function f(x: Int16, n: Int8) returns Int16\n  return x << n\nend\n", "shift count");
    common::check_err("function f(x: Int) returns Int\n  return x << 64\nend\n", "shift count `64` is out of range");
    common::check_err("function f(x: UInt8) returns UInt8\n  return rotateLeft(x, 8)\nend\n", "rotate count `8` is out of range");
    common::check_err("function f(x: Float) returns Float\n  return rotateLeft(x, 1)\nend\n", "requires an integer value");
    common::check_err("function f(x: Int) returns Int\n  return rotateLeft(x)\nend\n", "expects 2 argument(s)");
}

//! Phase 1.1.2: Gleam-style lowercase opaque generics, inference, explicit type arguments,
//! recursive `Own<T>` types, value-cycle rejection and `must` / `Secret` propagation.

mod common;

use sal_core::{Expr, Item, Stmt, TypeExpr, parse_module, pretty_print_module};

const BOX: &str = "record Box<a>\n  value: a\nend\nchoice Pair<a, b>\n  Both(left: a, right: b)\n  Neither\nend\n";

#[test]
fn parses_type_params_and_infers_function_params_in_order() {
    let module = parse_module("function swap(p: Pair<b, a>, x: c) returns a\n  return x\nend\n").expect("parse");
    let Item::Fn(f) = &module.items[0] else { panic!("fn") };
    assert_eq!(f.sig.type_params, ["b", "a", "c"]);
    let explicit = parse_module("function id<t>(x: t) returns t\n  return x\nend\n").expect("parse");
    let Item::Fn(g) = &explicit.items[0] else { panic!("fn") };
    assert_eq!(g.sig.type_params, ["t"]);
    let m = parse_module(BOX).expect("parse");
    let Item::Record(r) = &m.items[0] else { panic!("record") };
    assert_eq!(r.type_params, ["a"]);
    let Item::Choice(c) = &m.items[1] else { panic!("choice") };
    assert_eq!(c.type_params, ["a", "b"]);
    for bad in ["record Box<T>\n  v: T\nend\n", "record Box<a, a>\n  v: a\nend\n", "function f<A>(x: Int) returns Int\n  return x\nend\n"] {
        assert!(parse_module(bad).is_err(), "{bad}");
    }
}

#[test]
fn explicit_call_type_args_never_steal_comparisons() {
    let src = "function f(x: Int, y: Int, a: Int, b: Int) returns Bool\n  return x < y and a > (b)\nend\n";
    let m = parse_module(src).expect("parse");
    let Item::Fn(f) = &m.items[0] else { panic!("fn") };
    let Stmt::Return { value: Some(Expr::Binary { .. }), .. } = &f.body[0] else { panic!("binary {:?}", f.body[0]) };
    let call = parse_module("function g() returns Int\n  return ns::id<Int32>(1) as Int\nend\n").expect("parse");
    let Item::Fn(g) = &call.items[0] else { panic!("fn") };
    let Stmt::Return { value: Some(Expr::Cast { expr, .. }), .. } = &g.body[0] else { panic!("cast") };
    let Expr::Call { callee, type_args, .. } = expr.as_ref() else { panic!("call") };
    assert_eq!((callee.as_str(), type_args.as_slice()), ("ns::id", [TypeExpr::named("Int32")].as_slice()));
}

#[test]
fn generics_round_trip_through_the_pretty_printer() {
    let src = format!("{BOX}function wrap(x: a) returns Box<a>\n  return Box(value: x)\nend\nfunction use() returns Int32\n  let b = Box<Int32>(value: 1)\n  return mk<Int32>(b.value).value\nend\nfunction mk<t>(x: t) returns Box<t>\n  return Box(value: x)\nend\n");
    let m = parse_module(&src).expect("parse");
    let printed = pretty_print_module(&m);
    assert!(printed.contains("record Box<a>") && printed.contains("function wrap<a>(x: a)"), "{printed}");
    assert!(printed.contains("Box<Int32>(value: 1)") && printed.contains("mk<Int32>(b.value)"), "{printed}");
    let again = parse_module(&printed).expect("reparse");
    assert_eq!(pretty_print_module(&again), printed);
    common::check_ok(&src);
}

#[test]
fn infers_from_arguments_context_and_explicit_type_args() {
    common::check_ok(&format!("{BOX}function id(x: a) returns a\n  return x\nend\nfunction f() returns Int32\n  let a: Int32 = id(5)\n  let b = id<Int32>(6)\n  let c = Box(value: a + b)\n  let d: Box<Int32> = Box(value: 7)\n  return c.value + d.value + id(c).value\nend\n"));
    common::check_ok(&format!("{BOX}function f() returns Int\n  let p: Pair<Int, String> = Both(left: 1, right: \"x\")\n  let n: Pair<Int, Bool> = Neither\n  return match p\n    case Both(l, r)\n      l + stringLength(r)\n    case Neither\n      0\n  end\nend\n"));
    common::check_err("function nothing() returns Option<a>\n  return None\nend\nfunction f() returns Int\n  let x = nothing()\n  return 0\nend\n", "cannot infer type parameter");
    common::check_err(&format!("{BOX}function f() returns Int\n  let n = Neither\n  return 0\nend\n"), "cannot infer the type arguments");
    common::check_err("function id(x: a) returns a\n  return x\nend\nfunction f() returns Int\n  return id<Int, Int>(1)\nend\n", "expects 1 type argument");
    common::check_err("function f() returns Int\n  return stringLength<Int>(\"a\")\nend\n", "not generic");
    common::check_err(&format!("{BOX}function f() returns Int32\n  let b: Box<Int32> = Box(value: true)\n  return b.value\nend\n"), "expects `a`, got `Bool`");
}

#[test]
fn opaque_type_params_reject_arithmetic_fields_comparison_and_hash() {
    for (body, needle) in [
        ("x + y", "requires numeric"),
        ("x.field", "non-record type `a`"),
        ("x as Int", "cannot cast"),
    ] {
        common::check_err(&format!("function f(x: a, y: a) returns Int\n  let z = {body}\n  return 0\nend\n"), needle);
    }
    common::check_err("function f(x: a, y: a) returns Bool\n  return x == y\nend\n", "opaque type parameter");
    common::check_err("function f(x: a, y: a) returns Bool\n  return x < y\nend\n", "opaque type parameter");
    common::check_err("function f(x: a) returns UInt64\n  return hash(x)\nend\n", "opaque type parameter");
    common::check_err("function f(x: Int) returns b\n  return x\nend\n", "return type mismatch");
    common::check_err("function f() returns Int\n  let x: q = 1\n  return 0\nend\n", "unknown type `q`");
    common::check_err("record R\n  v: a\nend\n", "unknown type `a`");
    common::check_err("extern function e(x: a) returns a effects [ffi]\n", "cannot be generic");
}

#[test]
fn recursive_types_need_indirection() {
    common::check_ok("record Node\n  value: Int\n  next: Option<Own<Node>>\nend\nchoice Json\n  Null\n  Num(n: Int)\n  Arr(items: List<Json>)\n  Obj(keys: Map<String, Json>)\n  Wrap(inner: Own<Json>)\nend\n");
    common::check_ok("record Tree<a>\n  value: a\n  kids: List<Tree<a>>\nend\n");
    common::check_err("record Bad\n  next: Bad\nend\n", "without indirection");
    common::check_err("choice Loop\n  A(x: Loop)\n  B\nend\n", "without indirection");
    common::check_err("record P\n  q: Option<Q>\nend\nrecord Q\n  p: P\nend\n", "without indirection");
    common::check_err("record Box<a>\n  value: a\nend\nrecord Bad\n  b: Box<Bad>\nend\n", "without indirection");
}

#[test]
fn own_builtins_and_recursive_values_check() {
    common::check_ok("record Node\n  value: Int\n  next: Option<Own<Node>>\nend\nfunction push(take head: Option<Own<Node>>, v: Int) returns Option<Own<Node>> effects [alloc]\n  return Some(own(Node(value: v, next: take head)))\nend\nfunction first(xs: Option<Own<Node>>) returns Int\n  return match xs\n    case Some(n)\n      unbox(n).value\n    case None\n      0\n  end\nend\n");
    common::check_err("function f(x: Int) returns Own<Int>\n  return own(x)\nend\n", "effect violation");
    common::check_err("function f(x: Own<Int>, y: Own<Int, Int>) returns Int\n  return 0\nend\n", "unknown parameter type `Own<Int, Int>`");
}

const TOKEN: &str = "must record AuthToken\n  id: Int\nend\nrecord Box<a>\n  value: a\nend\n";

#[test]
fn must_and_secret_propagate_through_generic_instantiations() {
    common::check_err(&format!("{TOKEN}function f(take t: AuthToken) returns Int\n  let b = Box(value: take t)\n  return 0\nend\n"), "was not consumed");
    common::check_ok(&format!("{TOKEN}function f(take t: AuthToken) returns Box<AuthToken>\n  let b = Box(value: take t)\n  return b\nend\n"));
    common::check_err(&format!("{TOKEN}function f(take b: Box<AuthToken>) returns Int\n  let c = b\n  return 0\nend\n"), "linear `must`");
    common::check_err("record Box<a>\n  value: a\nend\nfunction leak(b: Box<Secret<Int>>) returns Int effects [io]\n  return printInt(b.value)\nend\n", "expects `Int`, got `Secret<Int>`");
    common::check_err("record Box<a>\n  value: a\nend\nfunction f(a: Box<Secret<Int>>, b: Box<Secret<Int>>) returns Bool\n  return a == b\nend\n", "secret");
    // A type parameter only reachable through `take` may be linear: the body must not copy it.
    common::check_err("record Pair2<a>\n  l: a\n  r: a\nend\nfunction dup(take x: a) returns Pair2<a>\n  return Pair2(l: x, r: x)\nend\n", "linear `must`");
    common::check_ok("record Pair2<a>\n  l: a\n  r: a\nend\nfunction dup(x: a) returns Pair2<a>\n  return Pair2(l: x, r: x)\nend\n");
    common::check_err(&format!("{TOKEN}record Pair2<a>\n  l: a\n  r: a\nend\nfunction dup(x: a) returns Pair2<a>\n  return Pair2(l: x, r: x)\nend\nfunction f(take t: AuthToken) returns Int\n  let p = dup(t)\n  return 0\nend\n"), "linear `must`");
    common::check_err("must record M\n  v: Int\nend\nfunction f(o: Option<M>) returns M\n  return unwrapOr(o, M(v: 1))\nend\n", "linear `must`");
}

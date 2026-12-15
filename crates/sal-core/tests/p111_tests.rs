//! `test "name" ... end` items and the `assert` / `assertEq` builtins.

mod common;

use sal_core::{EffectSet, Item, extract_refs, parse_module, pretty_print_module};

const ADD: &str = "function add(a: Int, b: Int) returns Int\n  return a + b\nend\n";

#[test]
fn test_items_parse_print_and_check_like_unit_functions() {
    let src = format!("{ADD}test \"adds small numbers\"\n  let total = add(2, 3)\n  assertEq(total, 5)\n  assert(total > 4)\nend\n");
    common::check_ok(&src);
    let module = parse_module(&src).expect("parse");
    let Item::Test(test) = &module.items[1] else { panic!("expected test item") };
    assert_eq!(test.name, "adds small numbers");
    assert_eq!(test.effects, EffectSet::none());
    assert!(test.namespace.is_empty());
    assert_eq!(module.items[1].kind_name(), "test");
    assert!(extract_refs(&module.items[1]).iter().any(|r| r.name == "add"), "test bodies reference callees");
    let printed = pretty_print_module(&module);
    assert!(printed.contains("test \"adds small numbers\" effects none\ndo\n"), "{printed}");
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    // Effects, `do` and early `return` are allowed.
    common::check_ok("extern function emit(n: Int) returns Unit effects [io, ffi]\ntest \"io\" effects [io, ffi] do\n  emit(1)\n  return\nend\n");
}

#[test]
fn test_items_follow_function_rules() {
    common::check_err("extern function emit(n: Int) returns Unit effects [io, ffi]\ntest \"pure\"\n  emit(1)\nend\n", "effect violation");
    common::check_err("test \"returns\"\n  return 1\nend\n", "return type mismatch");
    common::check_err("test \"dup\"\n  assert(true)\nend\ntest \"dup\"\n  assert(true)\nend\n", "duplicate test `dup`");
    common::check_err("must record Ticket\n  id: Int\nend\ntest \"leak\"\n  let t = Ticket(id: 1)\nend\n", "was not consumed");
    let err = parse_module("test missing_quotes\nend\n").expect_err("test names are strings");
    assert!(err.to_string().contains("expected a test name string"), "{err}");
}

#[test]
fn assert_builtins_type_check() {
    common::check_ok("function f(x: UInt8) returns Unit\n  assertEq(x, 3)\n  assertEq(3, x)\n  assert(x == 3)\n  return Unit\nend\n");
    common::check_ok("record P\n  x: Int\nend\nfunction f() returns Unit\n  assertEq(P(x: 1), P(x: 1))\n  return Unit\nend\n");
    common::check_err("function f() returns Unit\n  assert(1)\n  return Unit\nend\n", "`assert` expects a `Bool` condition, got `Int`");
    common::check_err("function f() returns Unit\n  assertEq(1, true)\n  return Unit\nend\n", "`assertEq` operands must have the same type, got `Int` and `Bool`");
    common::check_err("function f() returns Unit\n  assertEq(1)\n  return Unit\nend\n", "`assertEq` expects 2 argument(s), got 1");
    common::check_err("function f() returns Int\n  let u: Int = assert(true)\n  return u\nend\n", "declared `Int`, got `Unit`");
    // A user function named `assert` keeps working.
    common::check_ok("function assert(x: Int) returns Int\n  return x\nend\nfunction f() returns Int\n  return assert(4)\nend\n");
}

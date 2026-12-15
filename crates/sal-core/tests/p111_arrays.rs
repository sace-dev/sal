//! Array literals, `arraySet` and 32-bit array indices.

mod common;

use sal_core::{Expr, Item, Stmt, parse_module, pretty_print_module};

#[test]
fn array_literals_parse_print_and_infer_types() {
    let src = "function f() returns Int\n  let xs = [1, 2, 3]\n  let ys: Array<UInt8, 2> = [\n    250,\n    5,\n  ]\n  return arrayGet(xs, 0) + arrayLength(ys)\nend\n";
    common::check_ok(src);
    let module = parse_module(src).expect("parse");
    let Item::Fn(f) = &module.items[0] else { panic!("expected fn") };
    let Stmt::Let { value: Expr::ArrayLit { elements, .. }, .. } = &f.body[1] else { panic!("array literal") };
    assert_eq!(elements.len(), 2);
    let printed = pretty_print_module(&module);
    assert!(printed.contains("let xs = [1, 2, 3]") && printed.contains("= [250, 5]"), "{printed}");
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    // Literals flow into parameters and returns through the expected type.
    common::check_ok("function sum(xs: Array<Int32, 3>) returns Int32\n  return arrayGet(xs, 0) + arrayGet(xs, 1) + arrayGet(xs, 2)\nend\nfunction f() returns Int32\n  return sum([1, 2, 3])\nend\n");
    common::check_ok("function f() returns Array<Float, 2>\n  return [1.5, 2.5]\nend\n");
}

#[test]
fn array_literals_reject_mixed_elements_wrong_sizes_and_untyped_empties() {
    common::check_err("function f() returns Int\n  let xs = [1, true]\n  return 0\nend\n", "array literal element has type `Bool`, expected `Int`");
    common::check_err("function f() returns Int\n  let xs: Array<Int, 3> = [1, 2]\n  return 0\nend\n", "array literal has 2 element(s) but `Array<Int, 3>` expects 3");
    common::check_err("function f() returns Int\n  let xs = []\n  return 0\nend\n", "array literal needs at least one element");
    common::check_err("function f() returns Int\n  let xs: Array<Int, 1> = []\n  return 0\nend\n", "array literal has 0 element(s) but `Array<Int, 1>` expects 1");
    common::check_err("function f() returns Int\n  let xs: Array<UInt8, 1> = [300]\n  return 0\nend\n", "UInt8");
}

#[test]
fn array_indices_accept_int_int32_and_uint32() {
    for ty in ["Int", "Int64", "Int32", "UInt32"] {
        common::check_ok(&format!(
            "function f(xs: Array<Int, 4>, i: {ty}) returns Int\n  return arrayGet(xs, i)\nend\n"
        ));
        common::check_ok(&format!(
            "function f(edit xs: Array<Int, 4>, i: {ty}) returns Unit\n  arraySet(edit xs, i, 7)\n  return Unit\nend\n"
        ));
    }
    for ty in ["Int16", "UInt64", "Bool", "Float"] {
        common::check_err(
            &format!("function f(xs: Array<Int, 4>, i: {ty}) returns Int\n  return arrayGet(xs, i)\nend\n"),
            &format!("`arrayGet` index expects `Int`, `Int32` or `UInt32`, got `{ty}`"),
        );
    }
}

#[test]
fn array_set_requires_a_mutable_edit_array_and_matching_value() {
    common::check_ok("function f() returns Int\n  var xs = [1, 2, 3]\n  arraySet(edit xs, 1, 20)\n  return arrayGet(xs, 1)\nend\n");
    common::check_ok("record Bank\n  slots: Array<UInt8, 2>\nend\nfunction f(edit bank: Bank) returns Unit\n  arraySet(edit bank.slots, 0, 9)\n  return Unit\nend\n");
    common::check_err("function f() returns Int\n  let xs = [1, 2, 3]\n  arraySet(edit xs, 1, 20)\n  return 0\nend\n", "cannot pass immutable binding `xs` as `edit`");
    common::check_err("function f() returns Int\n  var xs = [1, 2, 3]\n  arraySet(xs, 1, 20)\n  return 0\nend\n", "`arraySet` expects its array as an `edit` argument");
    common::check_err("function f() returns Int\n  var xs = [1, 2, 3]\n  arraySet(edit xs, 1, true)\n  return 0\nend\n", "`arraySet` value expects `Int`, got `Bool`");
    common::check_err("function f() returns Int\n  var xs = [1, 2, 3]\n  arraySet(edit xs, 1)\n  return 0\nend\n", "`arraySet` expects 3 argument(s), got 2");
    common::check_err("function f() returns Int\n  var n = 1\n  arraySet(edit n, 0, 1)\n  return 0\nend\n", "`arraySet` expects fixed `Array<Item, size>`, got `Int`");
    // Plain reads of the edited array are copied out first (`arraySet(edit xs, arrayGet(xs,
    // 0), 1)` checks); a nested `edit` of it is still a real alias.
    common::check_err("function g(edit xs: Array<Int, 3>) returns Int\n  return 0\nend\nfunction f() returns Int\n  var xs = [1, 2, 3]\n  arraySet(edit xs, g(edit xs), 1)\n  return 0\nend\n", "MVS aliasing violation: `xs`");
    common::check_err("function f() returns Int\n  var xs = [1, 2, 3]\n  let n: Int = arraySet(edit xs, 0, 1)\n  return n\nend\n", "declared `Int`, got `Unit`");
}

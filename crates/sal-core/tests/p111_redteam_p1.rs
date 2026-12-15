//! Regression tests for the P1/P2 red-team findings against Phase 1.1.1 Wave 1 that
//! live in `sal-core`: `edit` of non-places, `arraySet` field-path aliasing, rotate
//! typing and constant counts, namespace/visibility resolution, qualified unit wraps,
//! `old(...)` of pattern bindings and `read`-only array builtins.

mod common;

use sal_core::{TargetIncompatibilityReason, analyze_module_targets, check_module, parse_module, pretty_print_module};

#[test]
fn p1_1_edit_arguments_must_be_local_places() {
    let color = "choice Color\n  Red\n  Green\nend\nfunction paint(edit c: Color) returns Unit\n  return Unit\nend\n";
    common::check_err(&format!("{color}function f() returns Unit\n  paint(edit Red)\n  return Unit\nend\n"), "must be a mutable variable or field, got `Red`");
    common::check_err(
        "function clear(edit o: Option<Int>) returns Unit\n  return Unit\nend\nfunction f() returns Unit\n  clear(edit None)\n  return Unit\nend\n",
        "must be a mutable variable or field",
    );
    common::check_err(
        "function touch(edit u: Unit) returns Unit\n  return Unit\nend\nfunction f() returns Unit\n  touch(edit Unit)\n  return Unit\nend\n",
        "must be a mutable variable or field, got `Unit`",
    );
    common::check_ok(&format!("{color}function f() returns Unit\n  var c = Red\n  paint(edit c)\n  return Unit\nend\n"));
}

#[test]
fn p1_2_array_set_uses_field_path_aliasing() {
    let rec = "record S\n  arr: Array<Int, 3>\n  idx: Int\n  val: Int\nend\n";
    common::check_ok(&format!("{rec}function f(edit s: S) returns Unit\n  arraySet(edit s.arr, s.idx, s.val)\n  return Unit\nend\n"));
    // The index and a plain-data value are copied out before the store, so reading the
    // edited array there is sequenced; a nested `edit` of an overlapping place still aliases.
    common::check_ok(&format!("{rec}function f(edit s: S) returns Unit\n  arraySet(edit s.arr, arrayGet(s.arr, 0), arrayGet(s.arr, 1) + 1)\n  return Unit\nend\n"));
    common::check_err(&format!("{rec}function f(edit s: S) returns Unit\n  arraySet(edit s.arr, 0, s.arr)\n  return Unit\nend\n"), "`arraySet` value expects `Int`");
    common::check_err(&format!("{rec}function g(edit s: S) returns Int\n  return 0\nend\nfunction f(edit s: S) returns Unit\n  arraySet(edit s.arr, 0, g(edit s))\n  return Unit\nend\n"), "MVS aliasing violation: `s`");
}

#[test]
fn p1_3_rotate_uses_expected_type_and_folds_constant_counts() {
    common::check_ok("function f() returns UInt8\n  let x: UInt8 = rotateLeft(1, 3)\n  return x\nend\n");
    common::check_ok("function f() returns UInt8\n  return rotateRight(1, 7)\nend\n");
    common::check_err("function f(x: UInt32) returns UInt32\n  return rotateLeft(x, 30 + 5)\nend\n", "rotate count `35` is out of range for `UInt32`");
    common::check_err("function f(x: UInt8) returns UInt8\n  return rotateLeft(x, 8 as UInt32)\nend\n", "rotate count `8` is out of range for `UInt8`");
    common::check_err("function f(x: Int32) returns Int32\n  return x << 30 + 5\nend\n", "shift count `35` is out of range for `Int32`");
    // A failing value operand is reported as such, never as an unknown `rotateLeft`.
    let module = parse_module("function f() returns Int\n  return rotateLeft(nope, missing)\nend\n").expect("parse");
    let diags = check_module(&module).expect_err("unknown operands").diagnostics;
    assert!(diags.iter().any(|d| d.message.contains("unknown identifier `nope`")), "{diags:?}");
    assert!(diags.iter().any(|d| d.message.contains("unknown identifier `missing`")), "{diags:?}");
    assert!(!diags.iter().any(|d| d.message.contains("unknown function or type `rotateLeft`")), "{diags:?}");
}

#[test]
fn p1_4_public_items_cannot_expose_private_types() {
    let hidden = "namespace a\n  private record Hidden\n    x: Int\n  end\n";
    common::check_err(&format!("{hidden}  function leak() returns Hidden\n    return Hidden(x: 1)\n  end\nend\n"), "public `a::leak` exposes private type `a::Hidden`");
    common::check_err(&format!("{hidden}  record Wrap\n    h: Hidden\n  end\nend\n"), "public `a::Wrap` exposes private type `a::Hidden`");
    common::check_err(&format!("{hidden}  choice Maybe\n    Has(h: Option<Hidden>)\n    Nothing\n  end\nend\n"), "public `a::Maybe` exposes private type `a::Hidden`");
    common::check_ok(&format!("{hidden}  private function keep() returns Hidden\n    return Hidden(x: 1)\n  end\n  function x() returns Int\n    return keep().x\n  end\nend\n"));
}

#[test]
fn p1_4_types_and_values_are_separate_namespaces() {
    // A public function cannot overwrite the visibility of a private record of the same name.
    common::check_err(
        "namespace a\n  private record Foo\n    x: Int\n  end\n  function Foo() returns Int\n    return 1\n  end\nend\nfunction g(f: a::Foo) returns Int\n  return 0\nend\n",
        "`a::Foo` is private to namespace `a`",
    );
}

#[test]
fn p1_4_block_bindings_and_result_do_not_leak_into_name_resolution() {
    common::check_ok("namespace a\n  choice Color\n    Red\n    Green\n  end\n  function g(c: Bool) returns Color\n    if c\n      let Red = 5\n    end\n    for Green in 0..2\n    end\n    return Red\n  end\nend\n");
    common::check_ok("namespace a\n  choice Mode\n    result\n    other\n  end\n  function f(result: Int) returns Int\n    ensures result >= 0\n    return result\n  end\nend\n");
}

#[test]
fn p1_4_builtin_generic_names_are_never_rewritten_or_hinted() {
    common::check_ok("namespace a\n  record Option\n    x: Int\n  end\n  function f(o: Option<Int>) returns Int\n    return 0\n  end\nend\n");
    common::check_ok("namespace a\n  record Set\n    x: Int\n  end\n  record Pool\n    x: Int\n  end\nend\nfunction g(s: Set<Int>, p: Pool<Int>) returns Int\n  return 0\nend\n");
}

#[test]
fn p1_5_qualified_unit_wraps_parse_check_and_roundtrip() {
    let src = "namespace money\n  unit Cents: Int\nend\nfunction f() returns money::Cents\n  return 100 money::Cents\nend\n";
    common::check_ok(src);
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    assert!(printed.contains("return 100 money::Cents"), "{printed}");
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    common::check_ok("unit Cents: Int\nfunction f(x: Int) returns Cents\n  return x Cents\nend\n");
}

#[test]
fn p1_10_old_rejects_pattern_bindings() {
    let shape = "choice Shape\n  Circle(r: Int)\n  Square(s: Int)\nend\n";
    common::check_err(
        &format!("{shape}function f(edit x: Int, sh: Shape) returns Int\n  ensures match sh\n    case Circle(r)\n      old(r) >= 0\n    case Square(s)\n      true\n  end\n  return 0\nend\n"),
        "`old(...)` may only reference function parameters, not the local binding `r`",
    );
    common::check_ok(&format!("{shape}function f(edit x: Int, sh: Shape) returns Int\n  ensures match sh\n    case Circle(r)\n      old(x) >= r\n    case Square(s)\n      true\n  end\n  return 0\nend\n"));
}

#[test]
fn p2_13_array_builtins_take_read_arguments() {
    common::check_err("function f() returns Int\n  var xs = [1, 2]\n  return arrayLength(edit xs)\nend\n", "`arrayLength` arguments are `read`, got `edit`");
    common::check_err("function f() returns Int\n  var xs = [1, 2]\n  return arrayGet(take xs, 0)\nend\n", "`arrayGet` arguments are `read`, got `take`");
}

#[test]
fn p2_15_tests_and_functions_with_one_name_keep_separate_target_reports() {
    let src = "function foo() returns Int\n  return 1\nend\ntest \"foo\"\n  assertEq(foo(), 1)\nend\n";
    common::check_ok(src);
    let module = parse_module(src).expect("parse");
    let report = analyze_module_targets(&module);
    let pending_test = TargetIncompatibilityReason::PendingLowering("test items".to_string());
    let has_pending_test = |r: &sal_core::SymbolTargetReport| r.targets.values().any(|t| t.reasons().contains(&pending_test));
    let function = report.for_item(&module.items[0]).expect("function report");
    let test = report.for_item(&module.items[1]).expect("test report");
    assert!(!has_pending_test(function), "{function:?}");
    assert!(has_pending_test(test), "{test:?}");
    assert!(report.functions.contains_key("foo") && report.tests.contains_key("foo"));
}

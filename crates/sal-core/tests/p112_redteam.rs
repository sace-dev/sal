//! Phase 1.1.2 Wave 1 red-team regressions (sal-core): phantom `must` parameters, generic
//! `assertEq`, cyclic units, slice lifetimes through branches, loops, temporaries, handle
//! aliases and allocating callees, nested views, instantiation well-formedness, `take` of
//! non-locals, linear rvalue sinks, call type-argument parsing and declaration names.

mod common;

use sal_core::{CapabilityTier, TargetId, TargetIncompatibilityReason, analyze_module_targets, parse_module};

const TOKEN: &str = "must record AuthToken\n  id: Int\nend\nrecord Phantom<a>\n  tag: Int\nend\nrecord Box<a>\n  value: a\nend\n";

#[test]
fn p0_1_phantom_type_params_stay_linear() {
    for body in [
        "function drop_must<a>(take x: a, p: Phantom<a>) returns Int\n  return 0\nend\n",
        "function dup_must<a>(take x: a, p: Phantom<a>) returns Int\n  let y = x\n  return 0\nend\n",
        "function stash_must<a>(take x: a, p: Phantom<a>) returns Box<a>\n  return Box(value: x)\nend\n",
    ] {
        let errs = common::errors(&format!("{TOKEN}{body}"));
        assert!(errs.iter().any(|e| e.contains("linear `must`")), "{errs:#?}\n{body}");
    }
    common::check_ok(&format!(
        "{TOKEN}function id_copy<a>(x: a, y: a) returns a\n  let z = x\n  return y\nend\nfunction f() returns Int\n  return id_copy(1, 2)\nend\n"
    ));
}

#[test]
fn p0_2_assert_eq_requires_structural_eq() {
    common::check_err("function leak_eq<a>(x: a, y: a) returns Unit\n  assertEq(x, y)\n  return\nend\n", "no structural equality");
    common::check_err("function f(s: Secret<Int>, g: Secret<Int>) returns Unit\n  assertEq(s, g)\n  return\nend\n", "secret");
    common::check_err("function f(xs: List<Int>, ys: List<Int>) returns Unit\n  assertEq(xs, ys)\n  return\nend\n", "no structural equality");
    common::check_ok("record P\n  x: Int\n  y: Float64\nend\nfunction f(a: Array<Int, 2>, p: P) returns Unit\n  assertEq(1, 1)\n  assertEq(1.5, 1.5)\n  assertEq(a, [1, 2])\n  assertEq(p, P(x: 1, y: 2.0))\n  return\nend\n");
}

#[test]
fn p0_3_cyclic_unit_comparison_terminates() {
    common::check_err("unit A: A\nfunction hang(x: A, y: A) returns Bool\n  return x == y\nend\n", "requires a numeric base type");
}

#[test]
fn p0_4_branch_and_assignment_slices_cannot_outlive_their_storage() {
    common::check_err("function f(c: Bool) returns Int\n  let other = [1, 2]\n  let s: Slice<Int> = if c\n    let local_arr = [10, 20]\n    asSlice(local_arr)\n  else\n    asSlice(other)\n  end\n  return sliceGet(s, 0)\nend\n", "does not outlive the branch");
    common::check_err("choice M\n  A(arr: Array<Int, 2>)\n  B\nend\nfunction f(m: M, d: Array<Int, 2>) returns Int\n  let s = match m\n    case A(arr)\n      asSlice(arr)\n    case B\n      asSlice(d)\n  end\n  return sliceGet(s, 0)\nend\n", "does not outlive the branch");
    common::check_err("function f() returns Int\n  let outer = [1, 2]\n  var s = asSlice(outer)\n  if true\n    let local_arr = [99, 100]\n    s = asSlice(local_arr)\n  end\n  return sliceGet(s, 0)\nend\n", "does not live as long as `s`");
    // Both outer arrays stay borrowed by the branch-valued slice.
    let both = "function f(c: Bool) returns Int\n  var a = [1, 2]\n  var b = [3, 4]\n  let s = if c\n    asSlice(a)\n  else\n    asSlice(b)\n  end\n  STEP\n  return sliceGet(s, 0)\nend\n";
    common::check_ok(&both.replace("STEP", "let n = sliceLength(s)"));
    common::check_err(&both.replace("STEP", "arraySet(edit a, 0, 9)"), "while slice `s` borrows it");
    common::check_err(&both.replace("STEP", "arraySet(edit b, 0, 9)"), "while slice `s` borrows it");
}

#[test]
fn p0_5_slices_borrow_places_and_mutators_check_every_root() {
    common::check_ok("function f() returns Int\n  return sliceGet(asSlice([1, 2]), 0)\nend\n");
    common::check_err("function f() returns Int\n  let s = asSlice([1, 2])\n  return sliceGet(s, 0)\nend\n", "not a temporary value");
    common::check_err("function f(a: String, b: String) returns Int effects [alloc]\n  let s = asStrSlice(stringConcat(a, b))\n  return strSliceLength(s)\nend\n", "not a temporary value");
    common::check_err("function f(xs: List<Int>) returns Int\n  let s = asSlice(xs as List<Int>)\n  return sliceLength(s)\nend\n", "not a temporary value");
    let list = "function f() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  let s = asSlice(xs)\n  STEP\n  return sliceLength(s)\nend\n";
    common::check_err(&list.replace("STEP", "let _ = listPush(xs as List<Int>, 99)"), "while slice `s` borrows it");
    common::check_err(&list.replace("STEP", "let _ = listDrop(if true\n    xs\n  else\n    xs\n  end)"), "while slice `s` borrows it");
}

const DROP_IT: &str = "function drop_it(xs: List<Int>) returns Bool effects [alloc]\n  let ys = listClone(xs)\n  return listDrop(ys)\nend\nfunction drop_str(s: String) returns Int effects [alloc]\n  return 0\nend\nfunction use_both(s: Slice<Int>, b: Bool) returns Int\n  return sliceLength(s)\nend\nfunction use_str(s: StrSlice, n: Int) returns Int\n  return n\nend\n";

#[test]
fn p0_6_handle_backed_slices_survive_helpers_aliases_and_same_call_drops() {
    let uaf = |body: &str| format!("{DROP_IT}function f() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  let _ = listPush(xs, 42)\n{body}end\n");
    common::check_err(&uaf("  let s = asSlice(xs)\n  let _ = drop_it(xs)\n  return sliceGet(s, 0)\n"), "pass to allocating `drop_it`");
    common::check_err(&uaf("  let ys = xs\n  let s = asSlice(xs)\n  let _ = listDrop(ys)\n  return sliceGet(s, 0)\n"), "while slice `s` borrows it");
    common::check_err(&uaf("  let s = asSlice(xs)\n  let ys = xs\n  let _ = listDrop(ys)\n  return sliceGet(s, 0)\n"), "while slice `s` borrows it");
    common::check_err(&uaf("  var ys: List<Int> = listNew()\n  ys = xs\n  let s = asSlice(ys)\n  let _ = listPush(xs, 1)\n  return sliceGet(s, 0)\n"), "while slice `s` borrows it");
    common::check_err(&uaf("  return use_both(asSlice(xs), listDrop(xs))\n"), "while a slice argument of this call borrows it");
    common::check_err(&uaf("  let t = \"abc\"\n  return use_str(asStrSlice(t), drop_str(t))\n"), "while a slice argument of this call borrows it");
    common::check_err(&format!("{DROP_IT}function g(a: List<Int>, b: List<Int>) returns Int effects [alloc]\n  let s = asSlice(a)\n  let _ = listPush(b, 1)\n  return sliceLength(s)\nend\n"), "while slice `s` borrows it");
    common::check_ok(&uaf("  let s = asSlice(xs)\n  return sliceGet(s, 0)\n"));
    common::check_ok(&uaf("  let ys = listClone(xs)\n  let s = asSlice(xs)\n  let _ = listDrop(ys)\n  return sliceGet(s, 0)\n"));
    common::check_ok("function f() returns Int\n  var arr = [1, 2]\n  let s = asSlice(arr)\n  let copy = arr\n  return sliceGet(s, 0) + arrayGet(copy, 1)\nend\n");
}

#[test]
fn p0_7_loop_carried_slice_borrows_are_rechecked() {
    let base = "function f() returns Int\n  var xs = [1, 2]\n  var ys = [3, 4]\n  var s = asSlice(xs)\n  LOOP\n  return sliceGet(s, 0)\nend\n";
    common::check_err(&base.replace("LOOP", "var i = 0\n  while i < 2\n    arraySet(edit ys, 0, 99)\n    s = asSlice(ys)\n    i = i + 1\n  end"), "while slice `s` borrows it");
    common::check_err(&base.replace("LOOP", "for i in 0..2\n    arraySet(edit ys, 0, 99)\n    s = asSlice(ys)\n  end"), "while slice `s` borrows it");
    common::check_ok(&base.replace("LOOP", "for i in 0..2\n    s = asSlice(ys)\n    let v = sliceGet(s, 0)\n  end"));
    let errs = common::errors(&base.replace("LOOP", "for i in 0..2\n    arraySet(edit ys, 0, 99)\n    s = asSlice(ys)\n  end"));
    assert_eq!(errs.len(), 1, "diagnostics must not duplicate across passes: {errs:#?}");
}

#[test]
fn p0_8_views_never_nest_in_options_results_or_arrays() {
    for value in ["Some(asSlice(arr))", "[asSlice(arr)]"] {
        common::check_err(&format!("function f() returns Int\n  let arr = [1, 2]\n  let v = {value}\n  return 0\nend\n"), "borrowed view");
    }
    common::check_err("function f() returns Int\n  let arr = [1, 2]\n  let r: Result<Slice<Int>, Int> = Ok(asSlice(arr))\n  return 0\nend\n", "borrowed view");
    common::check_err("function f() returns Int\n  let arr = [1, 2]\n  let r = Err(asSlice(arr))\n  return 0\nend\n", "borrowed view");
}

#[test]
fn p1_1_declared_and_instantiated_types_are_well_formed() {
    common::check_err("record BadFields\n  m: Map<Float64, Int>\n  s: Set<Secret<Int>>\nend\n", "must be hashable");
    common::check_err(&format!("{TOKEN}choice BadChoice\n  Hold(xs: List<AuthToken>)\nend\n"), "cannot hold linear `must`");
    common::check_err("record Bad5<k>\n  m: Map<k, Int>\nend\n", "must be hashable");
    common::check_err(&format!("{TOKEN}function f(p: Phantom<List<AuthToken>>) returns Int\n  return 0\nend\n"), "cannot hold linear `must`");
    let bag = format!("{TOKEN}record Bag<a>\n  xs: List<a>\nend\n");
    common::check_ok(&format!("{bag}function f(b: Bag<Int>) returns Int\n  return 0\nend\n"));
    common::check_err(&format!("{bag}function f(b: Bag<AuthToken>) returns Int\n  return 0\nend\n"), "instantiates an invalid field");
    common::check_err(&format!("{bag}function mk<a>() returns Bag<a> effects [alloc]\n  return Bag(xs: listNew())\nend\nfunction f() returns Int effects [alloc]\n  let b = mk<AuthToken>()\n  return 0\nend\n"), "invalid");
}

#[test]
fn p1_3_linear_rvalues_move_into_own_unbox_ok_or_and_with_context() {
    let base = format!("{TOKEN}extern function make_token() returns AuthToken effects [ffi]\n");
    common::check_ok(&format!("{base}function f(take tok: AuthToken) returns AuthToken effects [alloc]\n  return unbox(own(take tok))\nend\n"));
    common::check_ok(&format!("{base}function f() returns Own<AuthToken> effects [alloc, ffi]\n  return own(make_token())\nend\n"));
    common::check_ok(&format!("{base}function f(take opt: Option<AuthToken>) returns Result<AuthToken, Int>\n  return okOr(take opt, 0)\nend\n"));
    common::check_ok(&format!("{base}function f(take res: Result<AuthToken, Int>) returns Result<AuthToken, Int>\n  return withContext(take res, 99)\nend\n"));
    common::check_err(&format!("{base}function f(take tok: AuthToken) returns Own<AuthToken> effects [alloc]\n  let a = own(take tok)\n  return own(take tok)\nend\n"), "moved");
    common::check_err(&format!("{base}function f(take tok: AuthToken) returns Int effects [alloc]\n  let a = own(take tok)\n  return 0\nend\n"), "not consumed");
}

#[test]
fn p1_4_take_requires_a_local_variable() {
    let id = "function id<a>(take x: a) returns a\n  return x\nend\n";
    common::check_err(&format!("{id}function f() returns Unit\n  return id(take Unit)\nend\n"), "`take` needs a local variable");
    common::check_err(&format!("{id}function f() returns Option<Int>\n  let o: Option<Int> = id(take None)\n  return o\nend\n"), "`take` needs a local variable");
}

#[test]
fn p2_1_int_type_args_only_follow_a_comma() {
    // `x<1>(y)` is `(x < 1) > (y)`, not a call with type arguments.
    common::check_err("function f(x: Int, y: Int) returns Bool\n  return x<1>(y)\nend\n", "ordering `>` requires matching types");
}

#[test]
fn p2_3_str_slices_generics_and_aggregate_comparisons_classify_targets() {
    let module = parse_module("record P\n  x: Int32\nend\nfunction text(t: StrSlice) returns Int32\n  return 0\nend\nfunction id(x: a) returns a\n  return x\nend\nfunction same(p: P, q: P) returns Bool\n  return p == q\nend\nfunction scalar(x: Int32) returns Bool\n  return x == 1\nend\n").expect("parse");
    let report = analyze_module_targets(&module);
    let sym = |name: &str| report.functions.get(name).unwrap_or_else(|| panic!("{name}"));
    assert_eq!(sym("text").facts.capability_tier, CapabilityTier::Core32);
    // `monomorphize_module` lowers generic functions and structural record `==` everywhere.
    for name in ["id", "same", "scalar"] {
        assert_eq!(sym(name).facts.compatible_targets, TargetId::ALL.to_vec(), "{name}: {}", sym(name));
    }
    // `StrSlice` views need the SAL heap runtime, which Native and WASM link.
    assert_eq!(sym("text").facts.compatible_targets, [TargetId::Native, TargetId::Wasm, TargetId::Wasi], "{}", sym("text"));
    let generic = TargetIncompatibilityReason::UsesGenericType("StrSlice".to_string());
    assert_eq!(sym("text").reasons(TargetId::Rust), [generic]);
}

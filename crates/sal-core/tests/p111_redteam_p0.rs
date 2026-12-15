//! Regression tests for the P0 red-team findings against Phase 1.1.1 Wave 1:
//! the forgeable `Never` type, `break`/`continue` double-consumes of outer `must`
//! values, `and`/`or` divergence leaks, `assertEq` secret comparison and nested
//! `edit` / assignment aliasing inside call and constructor arguments.

use sal_core::{check_module, parse_module};

fn check_ok(src: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    if let Err(e) = check_module(&module) {
        panic!("check failed: {:?}\n{src}", e.diagnostics);
    }
}

fn check_err(src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let Err(err) = check_module(&module) else {
        panic!("expected check error containing `{needle}`\n{src}");
    };
    assert!(
        err.diagnostics.iter().any(|d| d.message.contains(needle)),
        "expected `{needle}` in {:?}\n{src}",
        err.diagnostics
    );
}

const TICKET: &str = "must record Ticket\n  id: Int\nend\nextern function redeem(take ticket: Ticket) returns Int effects [ffi]\n";
const AUTH: &str = "must record AuthToken\n  id: Int\nend\nrecord Never\n  x: Int\nend\n";

#[test]
fn p0_1_user_type_named_never_cannot_forge_tokens_or_declassify_secrets() {
    check_err(&format!("{AUTH}function forge() returns AuthToken\n  return Never(x: 1)\nend\n"), "return type mismatch");
    check_err(
        &format!("{AUTH}function mk() returns Never\n  return Never(x: 1)\nend\nfunction forge() returns AuthToken\n  return mk()\nend\n"),
        "expected `AuthToken`, got `Never`",
    );
    check_err(
        &format!("{AUTH}function leak(s: Secret<Int>) returns Int\n  let n: Never = s\n  return 0\nend\n"),
        "declared `Never`, got `Secret<Int>`",
    );
    check_err(
        "unit Never: Int\nfunction leak(s: Secret<Int>) returns Int\n  let n: Never = s\n  return 0\nend\n",
        "declared `Never`, got `Secret<Int>`",
    );
    // A user `Never` is an ordinary type, and real divergence still unifies with everything.
    check_ok(&format!("{AUTH}function mk() returns Never\n  return Never(x: 1)\nend\n"));
    check_ok("function f(x: Int) returns Int\n  let y: Int = if x > 0\n    return 1\n  else\n    return 2\n  end\nend\n");
}

#[test]
fn p0_2_break_and_continue_cannot_follow_consuming_an_outer_must_value() {
    check_err(
        &format!("{TICKET}function f(take t: Ticket, c: Bool) returns Int effects [ffi]\n  while c\n    if c\n      let _ = redeem(take t)\n      break\n    end\n  end\n  return redeem(take t)\nend\n"),
        "cannot consume outer linear `must` value `t` inside a loop before `break`",
    );
    // Both branches diverge, so the `if` hides the move from the loop's end-of-body check.
    check_err(
        &format!("{TICKET}function f(take t: Ticket, c: Bool) returns Int effects [ffi]\n  while c\n    if c\n      let _ = redeem(take t)\n      break\n    else\n      let _ = redeem(take t)\n      continue\n    end\n  end\n  return redeem(take t)\nend\n"),
        "inside a loop before `continue`",
    );
    check_err(
        &format!("{TICKET}function f(take t: Ticket, c: Bool) returns Int effects [ffi]\n  for i in 0..3\n    match c\n      case true\n        let _ = redeem(take t)\n        continue\n      case false\n        break\n    end\n  end\n  return redeem(take t)\nend\n"),
        "cannot consume outer linear `must` value `t` inside a loop before `continue`",
    );
    // Bound in the outer loop, consumed in the inner loop before `break`, consumed again after.
    check_err(
        &format!("{TICKET}function f(c: Bool) returns Int effects [ffi]\n  while c\n    let t = Ticket(id: 1)\n    while c\n      if c\n        let _ = redeem(take t)\n        break\n      end\n    end\n    let _ = redeem(take t)\n  end\n  return 0\nend\n"),
        "cannot consume outer linear `must` value `t` inside a loop before `break`",
    );
    // `return` leaves the function, so consuming right before it stays sound.
    check_ok(&format!(
        "{TICKET}function f(take t: Ticket, c: Bool) returns Int effects [ffi]\n  while c\n    if c\n      return redeem(take t)\n    end\n  end\n  return redeem(take t)\nend\n"
    ));
    check_ok(&format!(
        "{TICKET}function f(c: Bool) returns Int effects [ffi]\n  while c\n    let t = Ticket(id: 1)\n    let _ = redeem(take t)\n    break\n  end\n  return 0\nend\n"
    ));
}

const GATE: &str = "function g(x: Int) returns Bool\n  return x > 0\nend\n";

#[test]
fn p0_3_short_circuit_and_nested_returns_do_not_leak_divergence() {
    // The right operand of `and`/`or` may never run, so it cannot end the path.
    for op in ["and", "or"] {
        check_err(
            &format!("{GATE}function f(c: Bool) returns Int\n  let b = c {op} g(if c\n    return 1\n  else\n    return 2\n  end)\nend\n"),
            "not all control-flow paths return a value",
        );
    }
    // Bool-in-Int confusion: the leak used to skip checking the branch's `true` value.
    check_err(
        &format!("{GATE}function f(c: Bool) returns Int\n  let y: Int = if c\n    let b = false and g(if c\n      return 1\n    else\n      return 2\n    end)\n    true\n  else\n    5\n  end\n  return y\nend\n"),
        "`Bool`",
    );
    // A diverging `return` value inside one branch must not mark the whole `if` as diverging.
    check_err(
        "function f(c: Bool, d: Bool) returns Int\n  if c\n    return if d\n      return 1\n    else\n      return 2\n    end\n  end\nend\n",
        "not all control-flow paths return a value",
    );
    check_err(
        &format!("{TICKET}{GATE}function f(take t: Ticket, c: Bool) returns Int effects [ffi]\n  while c or g(if c\n    return redeem(take t)\n  else\n    return redeem(take t)\n  end)\n  end\nend\n"),
        "cannot move (`take`) a value inside the right-hand side of short-circuit",
    );
    // An unconditional diverging operand still ends the path.
    check_ok(&format!("{GATE}function f(c: Bool) returns Int\n  let b = g(if c\n    return 1\n  else\n    return 2\n  end) and c\nend\n"));
}

#[test]
fn p0_4_assert_eq_rejects_secret_comparison() {
    check_err(
        "function f(a: Secret<Int>, b: Secret<Int>) returns Unit\n  assertEq(a, b)\n  return Unit\nend\n",
        "information-flow violation: `assertEq` cannot compare secret-containing values",
    );
    check_err(
        "record Box\n  s: Secret<Int>\nend\nfunction f(a: Box, b: Box) returns Unit\n  assertEq(a, b)\n  return Unit\nend\n",
        "information-flow violation",
    );
    check_err("function f(s: Secret<Bool>) returns Unit\n  assert(s)\n  return Unit\nend\n", "`assert` expects a `Bool` condition");
    check_ok("function f(a: Int) returns Unit\n  assertEq(1, a)\n  assertEq(None, Some(a))\n  return Unit\nend\n");
}

const PAIR: &str = "record S\n  a: Int\n  b: Int\nend\nfunction bump(edit x: Int) returns Int\n  x = x + 1\n  return x\nend\n\
function pair(a: Int, b: Int) returns Int\n  return a + b\nend\nfunction swap(edit a: Int, edit b: Int) returns Unit\n  return Unit\nend\n";

fn with_call(call: &str) -> String {
    format!("{PAIR}function f(edit s: S) returns Int\n  {call}\n  return 0\nend\n")
}

#[test]
fn p0_5_nested_edits_and_branch_assignments_alias_sibling_arguments() {
    check_err(&with_call("let n = pair(s.a, bump(edit s.a))"), "MVS aliasing violation: `s.a`");
    check_err(&with_call("let n = pair(bump(edit s.a), bump(edit s.a))"), "MVS aliasing violation: `s.a`");
    check_err(&with_call("let n = pair(s.a, if true\n    s.a = 99\n    1\n  else\n    0\n  end)"), "MVS aliasing violation: `s.a`");
    check_err(&with_call("let n = pair(s.a + 1, bump(edit s.a))"), "MVS aliasing violation: `s.a`");
    check_err(&with_call("let n = pair(bump(edit s.a), s.a)"), "MVS aliasing violation: `s.a`");
    // Disjoint field paths stay legal.
    check_ok(&with_call("let n = pair(s.a, bump(edit s.b))"));
    check_ok(&with_call("let n = pair(bump(edit s.a), bump(edit s.b))"));
    check_ok(&with_call("swap(edit s.a, edit s.b)"));
}

const CTORS: &str = "record Pair\n  a: Int\n  b: Int\nend\nchoice Shape\n  Rect(w: Int, h: Int)\n  Dot\nend\n";

fn with_ctor(ctor: &str) -> String {
    format!("{PAIR}{CTORS}function f(edit s: S, edit ctr: Int) returns Int\n  {ctor}\n  return 0\nend\n")
}

#[test]
fn p0_5_record_and_variant_constructor_arguments_alias_like_call_arguments() {
    check_err(&with_ctor("let p = Pair(a: bump(edit ctr), b: bump(edit ctr))"), "MVS aliasing violation: `ctr`");
    check_err(&with_ctor("let p = Pair(a: ctr, b: bump(edit ctr))"), "MVS aliasing violation: `ctr`");
    check_err(&with_ctor("let p = Pair(a: bump(edit ctr), b: ctr + 1)"), "MVS aliasing violation: `ctr`");
    check_err(&with_ctor("let p = Pair(a: s.a, b: bump(edit s.a))"), "MVS aliasing violation: `s.a`");
    check_err(&with_ctor("let p = Pair(a: s.a, b: if true\n    s.a = 99\n    1\n  else\n    0\n  end)"), "MVS aliasing violation: `s.a`");
    check_err(&with_ctor("let k = Rect(w: bump(edit ctr), h: bump(edit ctr))"), "MVS aliasing violation: `ctr`");
    check_err(&with_ctor("let k = Rect(w: s.b, h: bump(edit s.b))"), "MVS aliasing violation: `s.b`");
    // Named arguments in any order alias the same way.
    check_err(&with_ctor("let p = Pair(b: ctr, a: bump(edit ctr))"), "MVS aliasing violation: `ctr`");
    // Disjoint field edits, plain reads and edits of separate variables stay legal.
    check_ok(&with_ctor("let p = Pair(a: bump(edit s.a), b: bump(edit s.b))"));
    check_ok(&with_ctor("let p = Pair(a: s.a, b: bump(edit s.b))"));
    check_ok(&with_ctor("let p = Pair(a: ctr, b: ctr + s.a)"));
    check_ok(&with_ctor("let k = Rect(w: bump(edit ctr), h: bump(edit s.a))"));
    check_ok(&with_ctor("let p = Pair(a: bump(edit ctr), b: 1)\n  let q = Pair(a: bump(edit ctr), b: 2)"));
}

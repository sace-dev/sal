mod common;

use sal_core::{Item, Stmt, TokenKind, check_module, parse_module, pretty_print_module, tokenize};

#[test]
fn lexes_new_operators_and_keywords() {
    let kinds: Vec<TokenKind> = tokenize("for break continue namespace public private test .. :: a & | ^ ~ << >>")
        .expect("lex")
        .into_iter()
        .map(|t| t.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::For,
            TokenKind::Break,
            TokenKind::Continue,
            TokenKind::Ident("namespace".to_string()),
            TokenKind::Ident("public".to_string()),
            TokenKind::Ident("private".to_string()),
            TokenKind::Ident("test".to_string()),
            TokenKind::DotDot,
            TokenKind::ColonColon,
            TokenKind::Ident("a".to_string()),
            TokenKind::Amp,
            TokenKind::Pipe,
            TokenKind::Caret,
            TokenKind::Tilde,
            TokenKind::Shl,
            TokenKind::Shr,
            TokenKind::Eof,
        ]
    );
    let err = tokenize("a && b").expect_err("`&&` stays rejected");
    assert!(err.message.contains("use `and`"), "{}", err.message);
    let err = tokenize("&x").expect_err("prefix `&` keeps the MVS habit hint");
    assert!(err.message.contains("read"), "{}", err.message);
    let err = tokenize("a || b").expect_err("`||` stays rejected");
    assert!(err.message.contains("use `or`"), "{}", err.message);
    assert!(matches!(tokenize("0..10").expect("range").as_slice(), [a, b, c, _]
        if a.kind == TokenKind::Int(0) && b.kind == TokenKind::DotDot && c.kind == TokenKind::Int(10)));
}

#[test]
fn var_is_mutable_let_shorthand_and_contextual() {
    let src = "function f() returns Int\n  var total = 1\n  var step: Int = 2\n  total = total + step\n  var other = 3\n  other = other + total\n  return other\nend\n";
    let module = parse_module(src).expect("parse var");
    check_module(&module).expect("check var");
    let Item::Fn(f) = &module.items[0] else { panic!("expected fn") };
    assert!(matches!(&f.body[0], Stmt::Let { mutable: true, ty: None, .. }));
    assert!(matches!(&f.body[1], Stmt::Let { mutable: true, ty: Some(_), .. }));
    // `let mut` is permanently rejected in favor of `var`.
    let err = parse_module("function legacy() returns Int\n  let mut x = 1\n  return x\nend\n")
        .expect_err("`let mut` must be rejected");
    assert!(
        err.message.contains("use `var` instead of `let mut` for mutable bindings"),
        "unexpected error: {err:?}"
    );
    // `var` remains usable as an ordinary identifier.
    common::check_ok("function g() returns Int do\n  let var: Int = 4\n  return var + 1\nend\n");
    common::check_err(
        "function h() returns Int do\n  let fixed = 1\n  fixed = 2\n  return fixed\nend\n",
        "cannot mutate immutable binding",
    );
}

#[test]
fn do_is_optional_before_function_bodies() {
    common::check_ok("function a(x: Int) returns Int\n  requires x > 0\n  return x\nend\n");
    common::check_ok("function b() returns Int effects none\n  return 1\nend\n");
    common::check_ok("function c()\nend\n");
    common::check_ok("function d() returns Int\ndo\n  return 1\nend\n");
    common::check_ok("function e() returns Int do return 2 end\n");
    let module = parse_module("function f() returns Int\n  return 1\nend\n").expect("parse");
    let printed = pretty_print_module(&module);
    let reprinted = pretty_print_module(&parse_module(&printed).expect("reparse"));
    assert_eq!(reprinted, printed);
}

#[test]
fn nested_generic_types_still_close_with_shift_token() {
    common::check_ok(
        "function f(value: Option<Option<Int>>) returns Option<Result<Int, Option<Int>>>\n  let inner: Option<Option<Int>> = value\n  return None\nend\n",
    );
}

const TICKET: &str = "must record Ticket\n  id: Int\nend\nextern function redeem(take ticket: Ticket) returns Int effects [ffi]\n";

#[test]
fn for_range_loops_type_check_and_roundtrip() {
    let src = "function sum(limit: Int) returns Int\n  var total = 0\n  for index in 0..limit\n    if index == 3\n      continue\n    end\n    if index > 7\n      break\n    end\n    total = total + index\n  end\n  return total\nend\n";
    common::check_ok(src);
    let printed = pretty_print_module(&parse_module(src).expect("parse"));
    assert!(printed.contains("for index in 0..limit"), "{printed}");
    assert!(printed.contains("continue") && printed.contains("break"), "{printed}");
    assert_eq!(pretty_print_module(&parse_module(&printed).expect("reparse")), printed);
    // Untyped literal bounds default to `Int` or take the sibling bound's width.
    common::check_ok("function f(limit: UInt8) returns UInt8\n  var last: UInt8 = 0\n  for index in 0..limit\n    last = index\n  end\n  return last\nend\n");
    common::check_ok("function f(first: Int16) returns Int16\n  var last: Int16 = 0\n  for index in first..10\n    last = index\n  end\n  return last\nend\n");
    common::check_ok("function f() returns Int\n  var count = 0\n  for index in 0..10\n    count = count + index\n  end\n  return count\nend\n");
}

#[test]
fn for_range_rejects_bad_bounds_and_mutating_the_loop_variable() {
    common::check_err("function f(limit: Float) returns Int\n  for index in 0.0..limit\n  end\n  return 0\nend\n", "range bounds must share one integer type");
    common::check_err("function f(a: Int8, b: Int16) returns Int\n  for index in a..b\n  end\n  return 0\nend\n", "range bounds must share one integer type");
    common::check_err("function f() returns Int\n  for index in 0..3\n    index = 5\n  end\n  return 0\nend\n", "cannot mutate immutable binding `index`");
}

#[test]
fn break_and_continue_are_only_valid_inside_loops() {
    common::check_err("function f() returns Int\n  break\nend\n", "`break` is only valid inside a `while` or `for` loop");
    common::check_err("function f() returns Int\n  if true\n    continue\n  end\n  return 1\nend\n", "`continue` is only valid inside a `while` or `for` loop");
    common::check_ok("function f() returns Int\n  var n = 0\n  while true\n    n = n + 1\n    if n > 3\n      break\n    end\n  end\n  return n\nend\n");
}

#[test]
fn break_and_continue_cannot_abandon_loop_local_must_values() {
    common::check_err(
        &format!("{TICKET}function f() returns Int effects [ffi]\n  for index in 0..3\n    let ticket = Ticket(id: index)\n    if index == 1\n      break\n    end\n    let _ = redeem(take ticket)\n  end\n  return 0\nend\n"),
        "`break` cannot abandon unconsumed linear `must` value `ticket",
    );
    common::check_err(
        &format!("{TICKET}function f() returns Int\n  var n = 0\n  while n < 3\n    n = n + 1\n    let ticket = Ticket(id: n)\n    continue\n  end\n  return 0\nend\n"),
        "`continue` cannot abandon unconsumed linear `must` value `ticket",
    );
    common::check_ok(&format!(
        "{TICKET}function f() returns Int effects [ffi]\n  var total = 0\n  for index in 0..3\n    let ticket = Ticket(id: index)\n    total = total + redeem(take ticket)\n    if total > 1\n      break\n    end\n  end\n  return total\nend\n"
    ));
    common::check_err(
        &format!("{TICKET}function f(take ticket: Ticket) returns Int effects [ffi]\n  for index in 0..3\n    let _ = redeem(take ticket)\n  end\n  return 0\nend\n"),
        "cannot consume outer linear `must` value `ticket` inside a `for` loop",
    );
}

#[test]
fn rejects_let_mut_and_omits_redundant_returns_unit_in_pretty_output() {
    let err = parse_module("function bad() returns Int\n  let mut x = 1\n  return x\nend\n")
        .expect_err("`let mut` must fail to parse");
    assert!(
        err.message.contains("use `var` instead of `let mut` for mutable bindings"),
        "unexpected parse error: {err:?}"
    );

    let input = "\
extern function notifyRaw(code: Int) returns Unit effects [ffi]\n\n\
interface Sink\n  function emit(code: Int) returns Unit effects [io]\nend\n\n\
function ping(code: Int) returns Unit effects [ffi]\ndo\n  notifyRaw(code)\nend\n";
    let expected = "\
extern function notifyRaw(code: Int) effects [ffi]\n\n\
interface Sink\n  function emit(code: Int) effects [io]\nend\n\n\
function ping(code: Int) effects [ffi]\ndo\n  notifyRaw(code)\nend\n";

    let parsed = parse_module(input).expect("parse input with explicit returns Unit");
    let formatted = pretty_print_module(&parsed);
    assert_eq!(formatted, expected);
    let reparsed = parse_module(&formatted).expect("reparse formatted output");
    assert_eq!(pretty_print_module(&reparsed), formatted);
    assert_eq!(reparsed.items.len(), parsed.items.len());
}

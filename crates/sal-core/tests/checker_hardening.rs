use sal_core::{
    BinOp, EffectSet, Expr, FnDecl, FnSig, Item, Module, Span, Stmt, TypeExpr, check_module,
    parse_module,
};

#[test]
fn match_tracks_linear_must_across_arms() {
    let valid_arm_consume = r#"
must record Ticket
  id: Int
end
extern function finish(take t: Ticket) returns Int effects [ffi]
function okMatch(flag: Bool) returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  match flag
    case true
      let _ = finish(take t)
    case false
      let _ = finish(take t)
  end
  return 0
end
"#;
    check_module(&parse_module(valid_arm_consume).expect("parse"))
        .expect("consuming linear `must` once in every match arm must succeed");

    let double_consume = r#"
must record Ticket
  id: Int
end
extern function finish(take t: Ticket) returns Int effects [ffi]
function badDouble(flag: Bool) returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  match flag
    case true
      let _ = finish(take t)
    case false
      let _ = finish(take t)
  end
  return finish(take t)
end
"#;
    let err = check_module(&parse_module(double_consume).expect("parse"))
        .expect_err("must reject using `t` after consumed in every match arm");
    assert!(err.diagnostics.iter().any(|d| d.message.contains("use of moved value `t`")));

    let partial_consume = r#"
must record Ticket
  id: Int
end
extern function finish(take t: Ticket) returns Int effects [ffi]
function badPartial(flag: Bool) returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  match flag
    case true
      let _ = finish(take t)
    case false
      let _ = 0
  end
  return 0
end
"#;
    let err2 = check_module(&parse_module(partial_consume).expect("parse"))
        .expect_err("must reject partial consume in match");
    assert!(err2.diagnostics.iter().any(|d| d.message.contains("only some arms")));
}

#[test]
fn match_tracks_linear_must_payloads_and_wildcard() {
    let payload_leak = r#"
must record Ticket
  id: Int
end
choice MaybeTicket
  Empty
  Full(t: Ticket)
end
function badPayload(take m: MaybeTicket) returns Int
do
  match m
    case Empty
      return 0
    case Full(x)
      let _ = 1
  end
  return 2
end
"#;
    let err3 = check_module(&parse_module(payload_leak).expect("parse"))
        .expect_err("must reject unconsumed pattern-bound linear payload");
    assert!(err3.diagnostics.iter().any(|d| d.message.contains("`x: Ticket`")));

    let payload_ok = r#"
must record Ticket
  id: Int
end
choice MaybeTicket
  Empty
  Full(t: Ticket)
end
extern function finish(take t: Ticket) returns Int effects [ffi]
function okPayload(take m: MaybeTicket) returns Int effects [ffi]
do
  match m
    case Empty
      return 0
    case Full(x)
      return finish(take x)
  end
end
"#;
    check_module(&parse_module(payload_ok).expect("parse"))
        .expect("consuming pattern-bound linear payload in match must succeed");

    let wildcard_drop = r#"
must record Ticket
  id: Int
end
choice MaybeTicket
  Empty
  Full(t: Ticket)
end
function badWild(take m: MaybeTicket) returns Int
do
  match m
    case Empty
      return 0
    else
      return 1
  end
end
"#;
    let err4 = check_module(&parse_module(wildcard_drop).expect("parse"))
        .expect_err("wildcard else discarding linear payload must fail");
    assert!(err4.diagnostics.iter().any(|d| d.message.contains("discards linear `must` payload")));
}

#[test]
fn if_while_short_circuit_nested_calls_and_contracts_enforce_linear_must() {
    for (label, src, needle) in [
        (
            "if_block_leak",
            "must record Ticket\n  id: Int\nend\nfunction bad(flag: Bool) returns Int do\n  if flag\n    let t = Ticket(id: 1)\n  end\n  return 0\nend",
            "not consumed before block exit",
        ),
        (
            "while_block_leak",
            "must record Ticket\n  id: Int\nend\nfunction bad(flag: Bool) returns Int do\n  while flag\n    let t = Ticket(id: 1)\n  end\n  return 0\nend",
            "not consumed before block exit",
        ),
        (
            "while_outer_move",
            "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction bad(flag: Bool) returns Int effects [ffi] do\n  let t = Ticket(id: 1)\n  while flag\n    let _ = finish(take t)\n  end\n  return finish(take t)\nend",
            "inside a `while` loop",
        ),
        (
            "short_circuit_and",
            "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Bool effects [ffi]\nfunction bad() returns Bool effects [ffi] do\n  let t = Ticket(id: 1)\n  return false and finish(take t)\nend",
            "short-circuit `and`",
        ),
        (
            "short_circuit_or",
            "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Bool effects [ffi]\nfunction bad() returns Bool effects [ffi] do\n  let t = Ticket(id: 1)\n  return true or finish(take t)\nend",
            "short-circuit `or`",
        ),
        (
            "nested_call_double_take",
            "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nextern function finishBoth(take t: Ticket, code: Int) returns Int effects [ffi]\nfunction bad() returns Int effects [ffi] do\n  let t = Ticket(id: 1)\n  return finishBoth(take t, finish(take t))\nend",
            "use of moved value `t`",
        ),
        (
            "requires_take_cheat",
            "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Bool effects [ffi]\nfunction bad(take ticket: Ticket) returns Int effects [ffi]\n  requires finish(take ticket)\ndo\n  return 0\nend",
            "contract clause",
        ),
    ] {
        let m = parse_module(src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(needle)),
            "{label}: expected `{needle}`, got {:?}",
            err.diagnostics
        );
    }
}

#[test]
fn match_exhaustiveness_pattern_typing_and_missing_return_checks() {
    for (label, src, needle) in [
        (
            "non_exhaustive_int",
            "function f(x: Int) returns Int do\n  match x\n    case 0\n      return 1\n  end\nend",
            "non-exhaustive `match` on `Int`",
        ),
        (
            "non_exhaustive_bool",
            "function f(b: Bool) returns Int do\n  match b\n    case true\n      return 1\n  end\nend",
            "non-exhaustive `match` on `Bool`",
        ),
        (
            "missing_return_int",
            "function f(flag: Bool) returns Int do\n  if flag\n    return 1\n  end\nend",
            "not all control-flow paths return a value",
        ),
        (
            "case_256_u8",
            "function f(x: UInt8) returns Int do\n  match x\n    case 256\n      return 1\n    else\n      return 0\n  end\nend",
            "out of range for `UInt8`",
        ),
        (
            "case_neg1_u8",
            "function f(x: UInt8) returns Int do\n  match x\n    case -1\n      return 1\n    else\n      return 0\n  end\nend",
            "out of range for `UInt8`",
        ),
        (
            "case_0_choice",
            "choice Color\n  Red\nend\nfunction f(c: Color) returns Int do\n  match c\n    case 0\n      return 1\n    else\n      return 0\n  end\nend",
            "does not match scrutinee of type `Color`",
        ),
        (
            "case_true_int",
            "function f(x: Int) returns Int do\n  match x\n    case true\n      return 1\n    else\n      return 0\n  end\nend",
            "does not match scrutinee of type `Int`",
        ),
    ] {
        let m = parse_module(src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(needle)),
            "{label}: expected `{needle}`, got {:?}",
            err.diagnostics
        );
    }
}

#[test]
fn recursive_secret_and_must_rules_and_unit_numeric_base() {
    for (label, src, needle) in [
        ("unit_secret_base", "unit Hidden: Secret<Int>", "requires a numeric base type"),
        (
            "unit_must_base",
            "must record Ticket\n  id: Int\nend\nunit Bad: Ticket",
            "requires a numeric base type",
        ),
        (
            "secret_in_record_sink",
            "record BoxS\n  s: Secret<Int>\nend\nextern function sink(b: BoxS) returns Unit effects [log, ffi]\nfunction leak(b: BoxS) returns Unit effects [log, ffi] do\n  sink(b)\n  return\nend",
            "information-flow violation",
        ),
        (
            "secret_in_option_sink",
            "extern function sink(o: Option<Secret<Int>>) returns Unit effects [net, ffi]\nfunction leak(o: Option<Secret<Int>>) returns Unit effects [net, ffi] do\n  sink(o)\n  return\nend",
            "information-flow violation",
        ),
        (
            "secret_in_array_sink",
            "extern function sink(a: Array<Secret<Int>, 4>) returns Unit effects [io, ffi]\nfunction leak(a: Array<Secret<Int>, 4>) returns Unit effects [io, ffi] do\n  sink(a)\n  return\nend",
            "information-flow violation",
        ),
        (
            "secret_in_choice_sink",
            "choice Msg\n  Public(v: Int)\n  Private(s: Secret<Int>)\nend\nextern function sink(m: Msg) returns Unit effects [ffi]\nfunction leak(m: Msg) returns Unit effects [ffi] do\n  sink(m)\n  return\nend",
            "information-flow violation",
        ),
        (
            "secret_eq_public_bool",
            "function cmp(a: Secret<Int>, b: Secret<Int>) returns Bool do\n  return a == b\nend",
            "information-flow violation",
        ),
        (
            "must_inside_non_must_record",
            "must record Ticket\n  id: Int\nend\nrecord Wrapper\n  t: Ticket\nend",
            "non-linear record `Wrapper` cannot contain linear `must` field",
        ),
        (
            "must_inside_option_dropped",
            "must record Ticket\n  id: Int\nend\nfunction leak(take o: Option<Ticket>) returns Int do\n  return 0\nend",
            "linear `must` value `o: Option<Ticket>`",
        ),
    ] {
        let m = parse_module(src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(needle)),
            "{label}: expected `{needle}`, got {:?}",
            err.diagnostics
        );
    }
}

#[test]
fn constructor_duplicates_const_folding_try_return_and_checker_depth() {
    for (label, src, needle) in [
        (
            "dup_record_field",
            "record Pair\n  a: Int\n  b: Int\nend\nfunction f() returns Pair do\n  return Pair(a: 1, a: 2)\nend",
            "duplicate field `a`",
        ),
        (
            "dup_variant_field",
            "choice Msg\n  Pair(a: Int, b: Int)\nend\nfunction f() returns Msg do\n  return Pair(a: 1, a: 2)\nend",
            "duplicate field `a`",
        ),
        (
            "const_u8_add_overflow",
            "function f() returns UInt8 do\n  return 200 + 100\nend",
            "out of range for `UInt8`",
        ),
        (
            "const_u8_sub_underflow",
            "function f() returns UInt8 do\n  return 10 - 20\nend",
            "out of range for `UInt8`",
        ),
        (
            "const_div_zero",
            "function f() returns Int do\n  return 100 / 0\nend",
            "division or remainder by zero",
        ),
        (
            "try_in_int_fn",
            "function f(r: Result<Int, String>) returns Int do\n  return try r\nend",
            "requires enclosing function",
        ),
        (
            "try_result_err_mismatch",
            "function f(r: Result<Int, String>) returns Result<Int, Int> do\n  let _ = try r\n  return f(r)\nend",
            "requires enclosing function",
        ),
    ] {
        let m = parse_module(src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(needle)),
            "{label}: expected `{needle}`, got {:?}",
            err.diagnostics
        );
    }

    let sp = Span::new(1, 1);
    let mut deep = Expr::IntLit(1, sp);
    for _ in 0..200 {
        deep = Expr::Binary {
            op: BinOp::Add,
            lhs: Box::new(deep),
            rhs: Box::new(Expr::IntLit(1, sp)),
            span: sp,
        };
    }
    let deep_mod = Module {
        items: vec![Item::Fn(FnDecl {
            sig: FnSig {
                is_unsafe: false,
                is_ghost: false, gpu_stage: None, link_name: None,
                type_params: Vec::new(),
                namespace: Vec::new(),
                visibility: sal_core::Visibility::Public,
                name: "deepExpr".to_string(),
                params: vec![],
                ret: TypeExpr::named("Int"),
                effects: EffectSet::none(),
                span: sp,
            },
            export_name: None, contracts: vec![],
            body: vec![Stmt::Return { value: Some(deep), span: sp }],
            target_overrides: Vec::new(),
        })],
    };
    let derr = check_module(&deep_mod).expect_err("200-deep AST must trigger checker depth guard");
    assert!(derr.diagnostics.iter().any(|d| d.message.contains("nesting depth")));
}

#[test]
fn try_early_exit_enforces_linear_must() {
    for (label, src) in [
        ("try_leaks_take_param", "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction g(take t: Ticket, r: Result<Int, Int>) returns Result<Int, Int> effects [ffi] do\n  let v = try r\n  let _ = finish(take t)\n  return r\nend"),
        ("try_leaks_local", "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction g(r: Result<Int, Int>) returns Result<Int, Int> effects [ffi] do\n  let t = Ticket(id: 1)\n  let v = try r\n  let _ = finish(take t)\n  return r\nend"),
        ("try_in_if_leaks", "must record Ticket\n  id: Int\nend\nextern function finish(take t: Ticket) returns Int effects [ffi]\nfunction g(take t: Ticket, r: Result<Int, Int>) returns Result<Int, Int> effects [ffi] do\n  if try r > 0\n    let _ = finish(take t)\n    return r\n  end\n  let _ = finish(take t)\n  return r\nend"),
    ] {
        let err = check_module(&parse_module(src).expect(label)).expect_err(label);
        assert!(err.diagnostics.iter().any(|d| d.message.contains("linear `must` value `t: Ticket`")), "{label}: {:?}", err.diagnostics);
    }
    check_module(&parse_module("must record Ticket\n  id: Int\nend\nextern function consumeAndReturnResult(take t: Ticket) returns Result<Int, Int> effects [ffi]\nextern function okInt(v: Int) returns Result<Int, Int> effects [ffi]\nfunction g(take t: Ticket) returns Result<Int, Int> effects [ffi] do\n  let v = try consumeAndReturnResult(take t)\n  return okInt(v)\nend").expect("parse ok")).expect("consuming `t` inside `try` operand must succeed");
}

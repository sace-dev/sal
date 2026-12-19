//! Audit item #9: linearity, `Secret<T>` and effect diagnostics carry concrete, valid SAL hints
//! (`match r` / `case Ok(v)` / `take`, `stdlib::crypto::secretEq`, `effects [..]` headers).

use sal_core::{check_module, parse_module};

const TICKET: &str = "must record Tk\n  id: Int\nend\n\
extern function mk() returns Result<Tk, Int> effects [ffi]\n\
extern function fin(take t: Tk) returns Int effects [ffi]\n";

/// `(message, hint)` of every diagnostic for `src` (which must parse and fail to check).
fn diags(src: &str) -> Vec<(String, String)> {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let err = check_module(&module).expect_err("program must be rejected");
    err.diagnostics.into_iter().map(|d| (d.message, d.suggestion.unwrap_or_default())).collect()
}

/// The hint of the first diagnostic whose message contains `message`.
fn hint_for(src: &str, message: &str) -> String {
    let all = diags(src);
    all.iter()
        .find(|(m, _)| m.contains(message))
        .map(|(_, h)| h.clone())
        .unwrap_or_else(|| panic!("no diagnostic containing `{message}`: {all:#?}"))
}

fn with_ticket(body: &str) -> String {
    format!("{TICKET}{body}")
}

const MATCH_RESULT: &str = "`match r` then `case Ok(v)` ... `case Err(e)` ... `end`";

#[test]
fn inspecting_linear_result_without_take_hints_match() {
    let src = with_ticket("function d() returns Int effects [ffi]\ndo\n  let r = mk()\n  if isErr(r)\n    return 0\n  end\n  return 1\nend\n");
    let hint = hint_for(&src, "cannot copy or read linear `must` value `r: Result<Tk, Int>`");
    assert!(hint.contains("cannot be inspected in place") && hint.contains("`isErr`"), "{hint}");
    assert!(hint.contains(MATCH_RESULT), "{hint}");
    assert!(hint.contains("`f(take r)`") && hint.contains("`return r`"), "{hint}");
}

#[test]
fn copying_linear_record_hints_take() {
    let src = with_ticket("function dup() returns Int effects [ffi]\ndo\n  let t = Tk(id: 1)\n  let copy = t\n  let a = fin(take t)\n  return fin(take copy)\nend\n");
    let hint = hint_for(&src, "cannot copy or read linear `must` value `t: Tk`");
    assert!(hint.contains("`f(take t)`") && hint.contains("`t.field`"), "{hint}");
}

#[test]
fn unconsumed_linear_values_hint_type_aware_consumption() {
    let result = with_ticket("function a() returns Int effects [ffi]\ndo\n  let r = mk()\n  return 0\nend\n");
    let hint = hint_for(&result, "was not consumed before scope exit");
    assert!(hint.contains(MATCH_RESULT) && hint.contains("`let v = try f(...)`"), "{hint}");
    let record = with_ticket("function b() returns Int effects [ffi]\ndo\n  let t = Tk(id: 1)\n  return 0\nend\n");
    let hint = hint_for(&record, "was not consumed before scope exit");
    assert!(hint.contains("consume `t`") && hint.contains("`f(take t)`") && hint.contains("`return t`"), "{hint}");
    assert!(!hint.contains("match"), "{hint}");
}

#[test]
fn one_branch_consumption_hints_every_branch() {
    let src = with_ticket("function br(c: Bool) returns Int effects [ffi]\ndo\n  let t = Tk(id: 1)\n  if c\n    let x = fin(take t)\n  else\n    let y = 1\n  end\n  return 0\nend\n");
    let hint = hint_for(&src, "is consumed on only one branch of `if`");
    assert!(hint.contains("on every branch of the `if`") && hint.contains("`f(take t)`"), "{hint}");
}

#[test]
fn discarded_linear_rvalue_hints_bind_then_match() {
    let src = with_ticket("function disc() returns Int effects [ffi]\ndo\n  mk()\n  return 0\nend\n");
    let hint = hint_for(&src, "cannot be discarded outside a consuming sink");
    assert!(hint.contains("`let r = ...`") && hint.contains(MATCH_RESULT) && hint.contains("`let v = try ...`"), "{hint}");
}

#[test]
fn shadowed_and_ignored_linear_values_hint_take() {
    let shadow = with_ticket("function sh() returns Int effects [ffi]\ndo\n  let t = Tk(id: 1)\n  let t = Tk(id: 2)\n  return fin(take t)\nend\n");
    let hint = hint_for(&shadow, "cannot shadow unconsumed linear `must` value `t: Tk`");
    assert!(hint.contains("`f(take t)`") && hint.contains("before rebinding"), "{hint}");
    let ignore = "must record Tk\n  id: Int\nend\nmust record Pair\n  t: Tk\n  n: Int\nend\n\
function ign(take p: Pair) returns Int\ndo\n  let Pair(t: _, n: n) = take p\n  return n\nend\n";
    let hint = hint_for(ignore, "cannot ignore linear field `t`");
    assert!(hint.contains("`t: x`") && hint.contains("`f(take x)`"), "{hint}");
}

#[test]
fn hinted_linear_forms_are_accepted() {
    let src = with_ticket("function a() returns Int effects [ffi]\ndo\n  let r = mk()\n  match r\n    case Ok(v)\n      return fin(take v)\n    case Err(e)\n      return e\n  end\nend\n\
function c() returns Result<Int, Int> effects [ffi]\ndo\n  let v = try mk()\n  return Ok(fin(take v))\nend\n");
    check_module(&parse_module(&src).expect("parse")).expect("the hinted `match r` and `try f(...)` forms check");
}

#[test]
fn secret_sink_branch_return_and_compare_hint_secret_eq() {
    let sink = "function emit(n: Secret<Int>) returns Unit effects [io]\ndo\n  return\nend\n\
function lk(s: Secret<Int>) returns Unit effects [io]\ndo\n  emit(s)\n  return\nend\n";
    let hint = hint_for(sink, "information-flow violation: cannot pass `Secret<Int>` into `emit`");
    assert!(hint.contains("never declassifies implicitly") && hint.contains("io") && hint.contains("`stdlib::crypto::secretEq(a, b)`"), "{hint}");

    let branch = "function bs(s: Secret<Bool>) returns Int\ndo\n  if s\n    return 1\n  end\n  return 0\nend\n";
    let hint = hint_for(branch, "`if` condition must be `Bool`, got `Secret<Bool>`");
    assert!(hint.contains("branching on `Secret<Bool>` leaks it") && hint.contains("`stdlib::crypto::secretEq(a, b)`"), "{hint}");
    let wh = "function ws(s: Secret<Bool>) returns Int\ndo\n  while s\n    return 1\n  end\n  return 0\nend\n";
    assert!(hint_for(wh, "`while` condition must be `Bool`").contains("branching on `Secret<Bool>`"));

    let ret = "function rs(s: Secret<Int>) returns Int\ndo\n  return s\nend\n";
    let hint = hint_for(ret, "return type mismatch in `rs`");
    assert!(hint.contains("`Secret<Int>` never converts implicitly to `Int`") && hint.contains("`secret(x)`"), "{hint}");
    let bind = "function lb(s: Secret<Int>) returns Int\ndo\n  let x: Int = s\n  return x\nend\n";
    assert!(hint_for(bind, "type mismatch in `let x`").contains("never converts implicitly to `Int`"));

    let cmp = "function cmp(a: Secret<Int>, b: Secret<Int>) returns Bool\ndo\n  return a == b\nend\n";
    let hint = hint_for(cmp, "cannot compare secret-containing values");
    assert!(hint.contains("not constant time") && hint.contains("`stdlib::crypto::secretEq(a, b)`"), "{hint}");
}

#[test]
fn missing_call_effects_use_sal_header_syntax() {
    let pure = "function al() returns String\ndo\n  return stringConcat(\"a\", \"b\")\nend\n";
    let all = diags(pure);
    let (msg, hint) = all.iter().find(|(m, _)| m.starts_with("effect violation")).expect("effect violation");
    assert!(msg.ends_with("missing effects [alloc]") && !msg.contains("[\""), "{msg}");
    assert!(hint.contains("declare `effects [alloc]` on `al`") && hint.contains("stays a pure helper"), "{hint}");

    let partial = "function emit(n: Int) returns Unit effects [io, net]\ndo\n  return\nend\n\
function io2() returns Unit effects [alloc]\ndo\n  emit(1)\n  return\nend\n";
    let all = diags(partial);
    let (msg, hint) = all.iter().find(|(m, _)| m.starts_with("effect violation")).expect("effect violation");
    assert!(msg.ends_with("missing effects [io, net]"), "{msg}");
    assert!(hint.contains("declare `effects [alloc, io, net]` on `io2` (adding `effects [io, net]`)"), "{hint}");
    assert!(hint.contains("stays an `effects [alloc]` helper"), "{hint}");
}

use sal_core::{check_module, parse_module};

fn assert_rejects(label: &str, src: &str, expected_msg: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
    let err = check_module(&module)
        .expect_err(&format!("{label}: expected type-check error containing `{expected_msg}`"));
    assert!(
        err.diagnostics.iter().any(|d| d.message.contains(expected_msg)),
        "{label}: expected diagnostic containing `{expected_msg}`, got {:?}",
        err.diagnostics
    );
}

fn assert_accepts(label: &str, src: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("{label}: parse failed: {e:?}"));
    if let Err(err) = check_module(&module) {
        panic!("{label}: expected clean check, got {:?}", err.diagnostics);
    }
}

#[test]
fn p0_1_rejects_equality_comparison_on_linear_must_values() {
    let base = "must record Ticket\n  id: Int\nend\n";
    for (label, fn_src) in [
        ("some_take_eq_none", "function bad(take t: Ticket) returns Bool do\n  return Some(take t) == None\nend"),
        ("none_eq_some_take", "function bad(take t: Ticket) returns Bool do\n  return None == Some(take t)\nend"),
        ("some_take_ne_none", "function bad(take t: Ticket) returns Bool do\n  return Some(take t) != None\nend"),
        ("ticket_rvalue_eq_ticket_rvalue", "function bad() returns Bool do\n  return Ticket(id: 1) == Ticket(id: 2)\nend"),
        ("ticket_rvalue_ne_ticket_rvalue", "function bad() returns Bool do\n  return Ticket(id: 1) != Ticket(id: 2)\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "cannot be discarded outside a consuming sink",
        );
    }
}

#[test]
fn p0_2_rejects_try_combined_with_linear_must_arguments() {
    let base = r#"
must record Ticket
  id: Int
end

must record Pair
  a: Ticket
  b: Int
end

extern function usePair(take t: Ticket, x: Int) returns Int effects [ffi]
extern function makeTicket() returns Result<Ticket, Int> effects [ffi]
"#;
    for (label, fn_src) in [
        ("ctor_take_must_with_try_sibling", "function bad(take t: Ticket, r: Result<Int, Int>) returns Result<Pair, Int> do\n  return Ok(Pair(a: take t, b: try r))\nend"),
        ("ctor_fresh_must_rvalue_with_try_sibling", "function bad(r: Result<Int, Int>) returns Result<Pair, Int> do\n  return Ok(Pair(a: Ticket(id: 1), b: try r))\nend"),
        ("call_take_must_with_try_sibling", "function bad(take t: Ticket, r: Result<Int, Int>) returns Result<Int, Int> effects [ffi] do\n  return Ok(usePair(take t, try r))\nend"),
        ("call_nested_try_with_must_sibling", "function bad(take t: Ticket, r: Result<Int, Int>) returns Result<Int, Int> effects [ffi] do\n  return Ok(usePair(take t, 1 + try r))\nend"),
        ("ctor_try_must_with_try_sibling", "function bad(r: Result<Int, Int>) returns Result<Pair, Int> effects [ffi] do\n  return Ok(Pair(a: try makeTicket(), b: try r))\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "cannot combine `try` with linear `must` argument",
        );
    }

    assert_accepts(
        "bind_try_before_constructing_must_pair",
        &format!("{base}\nfunction good(r: Result<Int, Int>) returns Result<Pair, Int> do\n  let x = try r\n  let t = Ticket(id: 1)\n  return Ok(Pair(a: take t, b: x))\nend\n"),
    );
    assert_accepts(
        "single_arg_ok_of_try_must",
        &format!("{base}\nfunction good() returns Result<Ticket, Int> effects [ffi] do\n  return Ok(try makeTicket())\nend\n"),
    );
}

#[test]
fn p0_3_rejects_field_projection_off_temporary_linear_must_values() {
    let base = r#"
must record Ticket
  id: Int
end

must record Pair
  t: Ticket
  tag: Int
end

record Plain
  a: Int
  b: Int
end

extern function makePair() returns Pair effects [ffi]
"#;
    for (label, fn_src) in [
        ("pair_ctor_rvalue_field_projection", "function bad(take t: Ticket) returns Int do\n  return Pair(t: take t, tag: 42).tag\nend"),
        ("ticket_ctor_rvalue_field_projection", "function bad() returns Int do\n  return Ticket(id: 7).id\nend"),
        ("call_result_must_field_projection", "function bad() returns Int effects [ffi] do\n  return makePair().tag\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "cannot be discarded outside a consuming sink",
        );
    }

    assert_accepts(
        "plain_record_rvalue_field_projection_allowed",
        &format!("{base}\nfunction ok() returns Int do\n  return Plain(a: 1, b: 2).a\nend\n"),
    );
}

#[test]
fn p0_5_rejects_wildcard_match_discarding_linear_must_records() {
    let base = r#"
must record Ticket
  id: Int
end

must record Holder
  t: Ticket
  tag: Int
end
"#;
    for (label, fn_src) in [
        ("wildcard_discards_must_record", "function bad(take t: Ticket) returns Int do\n  match t\n    else\n      return 0\n  end\nend"),
        ("wildcard_discards_record_containing_must", "function bad(take h: Holder) returns Int do\n  match h\n    else\n      return 0\n  end\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "wildcard `else` arm discards linear `must` value",
        );
    }
}

#[test]
fn p0_7_enforces_mvs_aliasing_across_compound_expressions() {
    let base = r#"
record Rec
  id: Int
end

record Inner
  x: Rec
end

record CtorPair
  a: Int
  b: Rec
end

record InnerPair
  a: Inner
  b: Rec
end

function inspect(r: Rec) returns Int do
  return r.id
end

function takeWithInt(x: Int, take r: Rec) returns Int do
  return x + r.id
end

function takeFirst(take r: Rec, x: Int) returns Int do
  return r.id + x
end

function editWithInt(x: Int, edit r: Rec) returns Int do
  r.id = r.id + x
  return r.id
end

function editFirst(edit r: Rec, x: Int) returns Int do
  r.id = r.id + x
  return r.id
end

function readBoth(a: Int, b: Int) returns Int do
  return a + b
end
"#;
    for (label, fn_src) in [
        ("ctor_compound_read_then_take", "function bad() returns CtorPair do\n  let r = Rec(id: 1)\n  return CtorPair(a: r.id + 1, b: take r)\nend"),
        ("ctor_call_read_then_take", "function bad() returns CtorPair do\n  let r = Rec(id: 1)\n  return CtorPair(a: inspect(r), b: take r)\nend"),
        ("ctor_nested_ctor_read_then_take", "function bad() returns InnerPair do\n  let r = Rec(id: 1)\n  return InnerPair(a: Inner(x: r), b: take r)\nend"),
        ("call_compound_read_then_take", "function bad() returns Int do\n  let r = Rec(id: 1)\n  return takeWithInt(r.id + 1, take r)\nend"),
        ("call_take_then_compound_read", "function bad() returns Int do\n  let r = Rec(id: 1)\n  return takeFirst(take r, r.id + 1)\nend"),
        ("call_compound_read_then_edit", "function bad() returns Int do\n  let mut r = Rec(id: 1)\n  return editWithInt(r.id + 1, edit r)\nend"),
        ("call_edit_then_compound_read", "function bad() returns Int do\n  let mut r = Rec(id: 1)\n  return editFirst(edit r, r.id + 1)\nend"),
        ("call_fn_read_then_edit", "function bad() returns Int do\n  let mut r = Rec(id: 1)\n  return editWithInt(inspect(r), edit r)\nend"),
    ] {
        assert_rejects(label, &format!("{base}\n{fn_src}\n"), "MVS aliasing violation");
    }

    assert_accepts(
        "shared_read_only_compound_args_allowed",
        &format!("{base}\nfunction good(r: Rec) returns Int do\n  return readBoth(r.id + 1, r.id + 2)\nend\n"),
    );
}

#[test]
fn p1_4_rejects_take_from_non_variable_in_ctors_and_builtin_variants() {
    let base = "record Box\n  x: Int\nend\n\nrecord Pair\n  a: Int\n  b: Int\nend\n";
    for (label, fn_src) in [
        ("ctor_take_field_access", "function bad(r: Box) returns Pair do\n  return Pair(a: take r.x, b: r.x)\nend"),
        ("some_take_field_access", "function bad(r: Box) returns Option<Int> do\n  return Some(take r.x)\nend"),
        ("ok_take_field_access", "function bad(r: Box) returns Result<Int, Int> do\n  return Ok(take r.x)\nend"),
        ("err_take_compound_expr", "function bad(r: Box) returns Result<Int, Int> do\n  return Err(take r.x)\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "cannot `take` from non-variable expression",
        );
    }
}

#[test]
fn p2_2_supports_symmetric_expected_type_hints_for_some_comparisons() {
    let ok_src = r#"
function checkSymmetric(
  opt32: Option<Int32>,
  optU8: Option<UInt8>,
  nested: Option<Option<Int32>>
) returns Bool do
  let a = Some(1) == opt32
  let b = opt32 == Some(1)
  let c = Some(1) != opt32
  let d = Some(255) == optU8
  let e = None == Some(1)
  let f = Some(1) == None
  let g = Some(None) == nested
  return a and b and c and d and e and f and g
end
"#;
    assert_accepts("symmetric_some_comparisons", ok_src);
    assert_rejects(
        "some_lhs_hint_enforces_u8_range",
        "function bad(optU8: Option<UInt8>) returns Bool do\n  return Some(256) == optU8\nend\n",
        "out of range",
    );
}

#[test]
fn linear_sink_default_deny_blocks_entire_rvalue_drop_class() {
    let base = r#"
must record Ticket
  id: Int
end

choice MaybeTicket
  Empty
  Full(t: Ticket)
end

record LocalTx
  id: Int
end

extern function peek(t: Ticket) returns Int effects [ffi]
extern function consume(take t: Ticket) returns Int effects [ffi]
extern function makeTicket() returns Result<Ticket, Int> effects [ffi]
function makeMaybe() returns MaybeTicket
  return Empty
end
extern function makeTickets() returns Array<Ticket, 2> effects [ffi]
"#;
    for (label, fn_src) in [
        ("read_param_drops_fresh_must_rvalue", "function bad() returns Int effects [ffi] do\n  return peek(Ticket(id: 1))\nend"),
        ("read_param_drops_try_must_rvalue", "function bad() returns Result<Int, Int> effects [ffi] do\n  return Ok(peek(try makeTicket()))\nend"),
        ("field_access_drops_try_must_rvalue", "function bad() returns Result<Int, Int> effects [ffi] do\n  return Ok((try makeTicket()).id)\nend"),
        ("bare_expr_stmt_drops_must_rvalue", "function bad() returns Int do\n  Ticket(id: 1)\n  return 0\nend"),
        ("choice_unit_variant_eq_drops_must_type", "function bad() returns Bool do\n  return Empty == Empty\nend"),
        ("array_builtin_drops_must_array_rvalue", "function bad() returns Int effects [ffi] do\n  return arrayLength(makeTickets())\nend"),
    ] {
        assert_rejects(
            label,
            &format!("{base}\n{fn_src}\n"),
            "cannot be discarded outside a consuming sink",
        );
    }

    let valid_sinks = format!(
        "{base}\n\
function bump(edit tx: LocalTx) returns Int do\n\
  tx.id = tx.id + 1\n\
  return tx.id\n\
end\n\
function goodSinks() returns Result<Int, Int> effects [ffi] do\n\
  let mut tx = LocalTx(id: 10)\n\
  let a = tx.id + bump(edit tx)\n\
  let b = consume(take Ticket(id: 1))\n\
  let t: Ticket = try makeTicket()\n\
  let c = consume(take t)\n\
  match makeMaybe()\n\
    case Full(inner)\n\
      return Ok(a + b + c + consume(take inner))\n\
    case Empty\n\
      return Ok(a + b + c)\n\
  end\n\
end\n"
    );
    assert_accepts("whitelisted_linear_sinks_and_local_borrows_pass", &valid_sinks);
}

#[test]
fn p1_5_rejects_old_result_and_nested_old_in_ensures() {
    assert_rejects(
        "old_result",
        "function badOldResult() returns Int\n  ensures old(result) == 1\ndo\n  return 1\nend\n",
        "cannot reference `result` inside `old(...)`",
    );
    assert_rejects(
        "old_nested",
        "function badNestedOld(x: Int) returns Int\n  ensures old(old(x)) == 1\ndo\n  return x\nend\n",
        "`old(...)` is only allowed inside `ensures`",
    );
    assert_accepts(
        "valid_old_and_result",
        "function goodOld(edit x: Int) returns Int\n  ensures result == old(x) + 1\ndo\n  x = x + 1\n  return x\nend\n",
    );
}

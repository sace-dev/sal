use sal_core::{check_module, parse_module};

#[test]
fn returning_live_must_variable_transfers_ownership_without_false_move_error() {
    let ok_src = r#"
must record Ticket
  id: Int
end

function makeTicket(id: Int) returns Ticket
do
  let t = Ticket(id: id)
  return t
end
"#;
    let m = parse_module(ok_src).expect("parse");
    check_module(&m).expect("returning live `must` variable should transfer ownership cleanly");
}

#[test]
fn returning_already_moved_must_variable_is_still_rejected() {
    let bad_src = r#"
must record Ticket
  id: Int
end

function consumeTicket(take ticket: Ticket) returns Int
do
  return 0
end

function badReturnMoved() returns Ticket
do
  let t = Ticket(id: 1)
  let _ = consumeTicket(take t)
  return t
end
"#;
    let m = parse_module(bad_src).expect("parse");
    let err = check_module(&m).expect_err("must reject returning an already-moved `must` variable");
    assert!(
        err.diagnostics
            .iter()
            .any(|d| d.message.contains("use of moved value `t`")),
        "unexpected diags: {:?}",
        err.diagnostics
    );
}

#[test]
fn rejects_take_and_read_on_same_root_in_either_order() {
    let take_then_read = r#"
record Boxed
  value: Int
end

function useBoth(take a: Boxed, b: Boxed) returns Int
do
  return b.value
end

function badOrder() returns Int
do
  let b = Boxed(value: 7)
  return useBoth(take b, b)
end
"#;
    let err1 = check_module(&parse_module(take_then_read).expect("parse"))
        .expect_err("must reject `take b` followed by `read b` in same call");
    assert!(
        err1.diagnostics
            .iter()
            .any(|d| d.message.contains("MVS aliasing violation")),
        "unexpected diags: {:?}",
        err1.diagnostics
    );

    let read_then_take = r#"
record Boxed
  value: Int
end

function useBoth(a: Boxed, take b: Boxed) returns Int
do
  return a.value
end

function badOrderRev() returns Int
do
  let b = Boxed(value: 7)
  return useBoth(b, take b)
end
"#;
    let err2 = check_module(&parse_module(read_then_take).expect("parse"))
        .expect_err("must reject `read b` followed by `take b` in same call");
    assert!(
        err2.diagnostics
            .iter()
            .any(|d| d.message.contains("MVS aliasing violation")),
        "unexpected diags: {:?}",
        err2.diagnostics
    );
}

#[test]
fn rejects_copying_or_reading_linear_must_binding_and_allows_valid_transfers() {
    let dup_src = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int effects [ffi]
function dup() returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  let copy = t
  let first = finish(take t)
  return finish(take copy)
end
"#;
    let err = check_module(&parse_module(dup_src).expect("parse"))
        .expect_err("must reject copying linear `must` value via `let copy = t`");
    assert!(
        err.diagnostics.iter().any(|d| {
            d.symbol == "dup"
                && d.message
                    .contains("cannot copy or read linear `must` value `t: Ticket`")
        }),
        "unexpected diags: {:?}",
        err.diagnostics
    );

    let field_read_src = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int effects [ffi]
function peekField() returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  let x = t.id
  let _ = finish(take t)
  return x
end
"#;
    check_module(&parse_module(field_read_src).expect("parse"))
        .expect("reading a scalar field preserves ownership for the later take");

    let valid_transfers = r#"
must record Ticket
  id: Int
end
extern function finish(take ticket: Ticket) returns Int effects [ffi]
function forward(take ticket: Ticket) returns Ticket
do
  return ticket
end
function branchTransfer(cond: Bool) returns Int effects [ffi]
do
  let t = Ticket(id: 1)
  let t2 = forward(take t)
  if cond
    return finish(take t2)
  else
    return finish(take t2)
  end
end
"#;
    check_module(&parse_module(valid_transfers).expect("parse"))
        .expect("valid `take` and `return` transfers of `must` values should pass");
}

#[test]
fn rejects_secret_leak_to_ffi_and_hw_sinks() {
    for effect in ["ffi", "hw"] {
        let src = format!(
            "extern function sink(secret: Secret<Int>) returns Unit effects [{effect}, ffi]\n\
             function leak(secret: Secret<Int>) returns Unit\n\
               effects [{effect}, ffi]\n\
             do\n\
               sink(secret)\n\
               return\n\
             end\n"
        );
        let err = check_module(&parse_module(&src).expect("parse"))
            .expect_err("must reject Secret flowing to ffi/hw sink")
            .diagnostics;
        assert!(
            err.iter()
                .any(|d| d.symbol == "leak" && d.message.contains("information-flow violation")),
            "effect `{effect}`: unexpected diags: {err:?}"
        );
    }
}

#[test]
fn nested_must_record_and_choice_ctor_accept_named_take_and_roundtrip() {
    let ok_src = r#"
must record Lease
  leaseId: Int
end

must record VaultSession
  sessionId: Int
  lease: Lease
end

choice MaybeLease
  HasLease(lease: Lease)
  NoLease
end

extern function closeSession(take s: VaultSession) returns Int effects [ffi]
extern function closeLease(take l: Lease) returns Int effects [ffi]

function closeMaybe(take m: MaybeLease) returns Int effects [ffi]
do
  match m
    case HasLease(lease)
      return closeLease(take lease)
    case NoLease
      return 0
  end
end

function openAndClose(id: Int, take lease: Lease) returns Int effects [ffi]
do
  let s = VaultSession(sessionId: id, lease: take lease)
  return closeSession(take s)
end

function openAndReturn(id: Int) returns VaultSession
do
  let lease = Lease(leaseId: id)
  return VaultSession(sessionId: id, lease: take lease)
end

function wrapInChoice(take lease: Lease) returns Int effects [ffi]
do
  let m = HasLease(lease: take lease)
  return closeMaybe(take m)
end
"#;
    let module = parse_module(ok_src).expect("parse nested must record with `field: take var`");
    check_module(&module).expect("nested must record construction via `take` must type-check");

    let formatted = sal_core::pretty_print_module(&module);
    assert!(
        formatted.contains("VaultSession(sessionId: id, lease: take lease)"),
        "expected canonical `lease: take lease`, got:\n{formatted}"
    );
    let reparsed = parse_module(&formatted).expect("reparse pretty-printed module");
    check_module(&reparsed).expect("reparsed module must still type-check");
    assert_eq!(sal_core::pretty_print_module(&reparsed), formatted);
}

#[test]
fn nested_must_record_ctor_preserves_linear_soundness() {
    let base = r#"
must record Lease
  leaseId: Int
end

must record VaultSession
  sessionId: Int
  lease: Lease
end

must record LeasePair
  first: Lease
  second: Lease
end

extern function closeLease(take l: Lease) returns Int effects [ffi]
extern function closeSession(take s: VaultSession) returns Int effects [ffi]
"#;
    for (label, fn_src, expected_msg) in [
        (
            "missing_take_in_ctor",
            "function bad(id: Int, take lease: Lease) returns VaultSession do\n  return VaultSession(sessionId: id, lease: lease)\nend",
            "cannot copy or read linear `must` value",
        ),
        (
            "double_take_after_ctor",
            "function bad(id: Int, take lease: Lease) returns Int effects [ffi] do\n  let s = VaultSession(sessionId: id, lease: take lease)\n  let a = closeLease(take lease)\n  return a + closeSession(take s)\nend",
            "use of moved value `lease`",
        ),
        (
            "double_take_in_same_ctor",
            "function bad(take lease: Lease) returns LeasePair do\n  return LeasePair(first: take lease, second: take lease)\nend",
            "use of moved value `lease`",
        ),
        (
            "read_after_move_into_ctor",
            "function bad(id: Int, take lease: Lease) returns Int effects [ffi] do\n  let s = VaultSession(sessionId: id, lease: take lease)\n  let leaked = lease.leaseId\n  return leaked + closeSession(take s)\nend",
            "use of moved value `lease`",
        ),
        (
            "unconsumed_outer_must_record",
            "function bad(id: Int, take lease: Lease) returns Int do\n  let s = VaultSession(sessionId: id, lease: take lease)\n  return id\nend",
            "was not consumed before scope exit",
        ),
        (
            "edit_mode_in_record_ctor",
            "function bad(id: Int, edit lease: Lease) returns Int effects [ffi] do\n  let s = VaultSession(sessionId: id, lease: edit lease)\n  return closeSession(take s)\nend",
            "cannot pass `edit` argument in record `VaultSession` constructor",
        ),
    ] {
        let src = format!("{base}\n{fn_src}\n");
        let m = parse_module(&src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(expected_msg)),
            "{label}: expected `{expected_msg}`, got {:?}",
            err.diagnostics
        );
    }

    let dup_mode = format!(
        "{base}\nfunction bad(id: Int, take lease: Lease) returns VaultSession do\n  return VaultSession(sessionId: id, take lease: take lease)\nend\n"
    );
    let perr = parse_module(&dup_mode).expect_err("duplicate mode qualifier must fail parsing");
    assert!(
        perr.message.contains("duplicate parameter mode qualifier"),
        "got: {}",
        perr.message
    );
}

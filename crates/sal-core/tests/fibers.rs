//! `effects [concurrent]`, `scope`, `spawn` and `select`: parsing, printing and checks.

use sal_core::{CheckError, FiberKind, FiberWait, Item, Stmt, check_module, parse_module, pretty_print_module};

const TYPES: &str = "\
must record ChannelSender<item>
  handle: Int
end

must record ChannelReceiver<item>
  handle: Int
end

must record Ticket
  id: Int
end

function use(take ticket: Ticket) returns Int
do
  let Ticket(id: id) = take ticket
  return id
end

";

/// The messages of the parser or the checker for `source` behind [`TYPES`].
fn errors(source: &str) -> Vec<String> {
    match parse_module(&format!("{TYPES}{source}")).map(|module| check_module(&module)) {
        Ok(Ok(())) => Vec::new(),
        Ok(Err(CheckError { diagnostics })) => diagnostics.into_iter().map(|one| one.message).collect(),
        Err(error) => vec![error.to_string()],
    }
}

fn assert_clean(source: &str) {
    assert_eq!(errors(source), Vec::<String>::new(), "{source}");
}

fn assert_error(source: &str, part: &str) {
    let found = errors(source);
    assert!(found.iter().any(|one| one.contains(part)), "no `{part}` in {found:?} for:\n{source}");
}

/// A function with the effects and parameters that the fiber statements need.
fn fiber_function(body: &str) -> String {
    format!(
        "function run(edit texts: ChannelReceiver<String>, edit numbers: ChannelSender<Int>, take ticket: Ticket) \
         returns Int effects [alloc, io, concurrent]\ndo\n{body}end\n"
    )
}

const EVERY_FORM: &str = "\
function run(edit s: Scope, take x: Int, edit rx: ChannelReceiver<String>, edit tx: ChannelSender<Int>)
  effects [alloc, io, concurrent]
do
  scope inner do
    spawn(edit inner) do
      let y = x
    end
    spawn(edit s, take x) do
      return
    end
    select
      case recv(edit rx) => message
        printText(message)
      case recv(edit rx)
      case send(edit tx, 4)
        return
      case after(10 * 2)
      case cancelled
        return
      case closed
    end
  end
end
";

#[test]
fn every_form_parses_checks_and_prints_to_itself() {
    let source = format!("{TYPES}{EVERY_FORM}");
    let module = parse_module(&source).expect("parse");
    check_module(&module).expect("check");
    let printed = pretty_print_module(&module);
    let again = parse_module(&printed).expect("parse of the printed text");
    assert!(module.eq_ignoring_spans(&again), "another program after printing:\n{printed}");
    assert_eq!(pretty_print_module(&again), printed);
    for line in EVERY_FORM.lines().filter(|line| line.starts_with("    ")) {
        assert!(printed.contains(&format!("\n{line}\n")), "line `{line}` is not in:\n{printed}");
    }
}

#[test]
fn arms_keep_their_word_arguments_and_binding() {
    let module = parse_module(EVERY_FORM).expect("parse");
    let Some(Item::Fn(function)) = module.items.first() else { panic!("no function") };
    let [Stmt::Fiber(scope)] = function.body.as_slice() else { panic!("no scope: {:?}", function.body) };
    assert_eq!((scope.kind, scope.arms[0].binding.as_deref()), (FiberKind::Scope, Some("inner")));
    let [Stmt::Fiber(first), Stmt::Fiber(second), Stmt::Fiber(select)] = scope.arms[0].body.as_slice() else {
        panic!("three statements in {:?}", scope.arms[0].body)
    };
    assert_eq!((first.kind, first.arms[0].args.len()), (FiberKind::Spawn, 1));
    assert_eq!((second.kind, second.arms[0].args.len()), (FiberKind::Spawn, 2));
    assert_eq!(select.kind, FiberKind::Select);
    let arms: Vec<_> = select.arms.iter().map(|arm| (arm.wait, arm.args.len(), arm.binding.as_deref())).collect();
    assert_eq!(
        arms,
        [
            (FiberWait::Receive, 1, Some("message")),
            (FiberWait::Receive, 1, None),
            (FiberWait::Send, 2, None),
            (FiberWait::After, 1, None),
            (FiberWait::Cancelled, 0, None),
            (FiberWait::Closed, 0, None),
        ]
    );
}

#[test]
fn the_words_stay_ordinary_names() {
    assert_clean(
        "\
function spawn(count: Int) returns Int
do
  return count
end

function names(select: Int) returns Int
do
  var scope = 4
  scope = spawn(select)
  spawn(2)
  match select
    case 1
      return scope
    else
      return select
  end
end
",
    );
}

#[test]
fn each_statement_needs_the_effect() {
    for (statement, word) in [
        ("scope inner do\n  end", "scope"),
        ("spawn(edit s) do\n  end", "spawn"),
        ("select\n    case closed\n  end", "select"),
    ] {
        let source = |effects: &str| format!("function run(edit s: Scope) effects {effects}\ndo\n  {statement}\nend\n");
        assert_clean(&source("[concurrent]"));
        assert_error(&source("[alloc, io]"), &format!("cannot use `{word}`; missing effects [concurrent]"));
    }
}

#[test]
fn the_effect_reaches_callers_and_unknown_effects_name_it() {
    let callee = "function wait() effects [concurrent]\ndo\n  scope s do\n  end\nend\n\n";
    assert_clean(&format!("{callee}function run() effects [concurrent]\ndo\n  wait()\nend\n"));
    assert_error(&format!("{callee}function run() effects none\ndo\n  wait()\nend\n"), "missing effects [concurrent]");
    assert_error("function run() effects [parallel]\ndo\nend\n", "hw, ffi, concurrent)");
}

#[test]
fn incomplete_statements_are_syntax_errors() {
    for (body, part) in [
        ("  scope s do\n", "`end`"),
        ("  select\n    case closed\n    case other(1)\n  end\n", "expected `recv`, `send`, `after`"),
        ("  select\n    case closed extra\n  end\n", "expected end of line behind the arm"),
        ("  select\n    case recv(edit texts) =>\n  end\n", "name for the received value"),
    ] {
        assert_error(&fiber_function(body), part);
    }
}

#[test]
fn a_spawned_fiber_owns_what_it_takes() {
    let run = |inside: &str, behind: &str| {
        fiber_function(&format!("  scope s do\n    spawn(edit s, take ticket) do\n{inside}    end\n{behind}  end\n  return 0\n"))
    };
    assert_clean(&run("      let _ = use(take ticket)\n", ""));
    assert_error(&run("      let _ = use(take ticket)\n", "    let _ = use(take ticket)\n"), "use of moved value `ticket`");
    assert_error(&run("", ""), "`ticket: Ticket` (bound at line 19) was not consumed");
}

#[test]
fn a_spawned_fiber_only_reads_other_bindings() {
    let run = |inside: &str| {
        format!("function run() effects [concurrent]\ndo\n  var total = 1\n  scope s do\n    spawn(edit s) do\n{inside}    end\n  end\nend\n")
    };
    assert_clean(&run("      let copy = total\n"));
    assert_error(&run("      total = 2\n"), "`total`");
    assert_error(&run("      return 2\n"), "Unit");
    assert_error("function run(edit s: Scope) effects [concurrent]\ndo\n  spawn(1) do\n  end\nend\n", "`spawn` needs its scope");
}

#[test]
fn select_arms_agree_on_what_they_consume() {
    let run = |first: &str, second: &str| {
        fiber_function(&format!("  select\n    case closed\n{first}    case cancelled\n{second}  end\n  return 0\n"))
    };
    let consume = "      let _ = use(take ticket)\n";
    assert_clean(&run(consume, consume));
    assert_error(&run(consume, ""), "`ticket` is consumed on only some arms of `select`");
    assert_clean(&fiber_function(
        "  select\n    case closed\n      return use(take ticket)\n    case cancelled\n      return use(take ticket)\n  end\n",
    ));
}

#[test]
fn select_checks_its_channels_and_values() {
    let run = |arm: &str| {
        fiber_function(&format!("  select\n    case {arm}\n    case closed\n  end\n  return use(take ticket)\n"))
    };
    assert_clean(&run("recv(edit texts) => text\n      printText(text)"));
    assert_error(&run("recv(edit texts) => text\n      let sum = text + 1"), "String");
    assert_error(&run("recv(edit numbers)"), "needs a `ChannelReceiver`");
    assert_error(&run("send(edit texts, 1)"), "needs a `ChannelSender`");
    assert_error(&run("recv(edit ticket)"), "immutable binding `ticket`");
    assert_error(&run("recv(edit 4)"), "must be a mutable variable or field");
    assert_error(&run("send(edit numbers)"), "takes 2 argument(s), got 1");
    assert_error(&run("after(\"soon\")"), "String");
}

#[test]
fn only_the_exact_runtime_calls_can_be_declared() {
    for good in [
        "sal_rt_sched_init(workers: Int) effects [concurrent]",
        "sal_rt_scope_enter() returns Int effects [concurrent]",
        "sal_rt_chan_send(channel: Int, value: Int) returns Int effects [concurrent]",
        "sal_rt_fiber_spawn(scope: Int, code: Int, data: Int) returns Int effects [concurrent]",
        "sal_rt_scope_cancel(scope: Int) effects [concurrent]",
        "sal_rt_scope_cancel(edit scope: Scope) effects [concurrent]",
        "sal_rt_fiber_sleep_ms(duration: Int) returns Int effects [concurrent]",
        "sal_rt_reactor_shutdown() effects [concurrent, net]",
        "sal_rt_tcp_connect(host: String, port: Int, timeout: Int) returns Int effects [concurrent, io, net]",
        "sal_rt_tcp_read(stream: Int, most: Int, timeout: Int) returns Bytes effects [alloc, concurrent, net]",
        "sal_rt_udp_send_to(socket: Int, host: String, port: Int, data: Bytes) returns Int effects [concurrent, net]",
    ] {
        assert_clean(&format!("extern function {good}\n"));
    }
    for bad in [
        "sal_rt_scope_enter() returns Int",
        "sal_rt_scope_enter() returns Int effects [ffi]",
        "sal_rt_scope_enter() effects [concurrent]",
        "sal_rt_chan_send(channel: Int, value: Secret<Int>) returns Int effects [concurrent]",
        "sal_rt_chan_send(channel: Int, value: String) returns Int effects [concurrent]",
        "sal_rt_chan_send(channel: Int, edit value: Int) returns Int effects [concurrent]",
        "sal_rt_chan_send(channel: Int) returns Int effects [concurrent]",
        "sal_rt_chan_peek(channel: Int) returns Int effects [concurrent]",
        "sal_rt_scope_cancel(scope: Scope) effects [concurrent]",
        "sal_rt_net_close(handle: Int) returns Int effects [concurrent]",
        "sal_rt_tcp_connect(host: String, port: Int, timeout: Int) returns Int effects [net]",
        "sal_rt_tcp_connect(host: Int, port: Int, timeout: Int) returns Int effects [concurrent, net]",
        "sal_rt_tcp_read(stream: Int, most: Int, timeout: Int) returns Bytes effects [concurrent, net]",
        "sal_rt_tcp_write(stream: Int, data: Secret<Bytes>, timeout: Int) returns Int effects [concurrent, net]",
    ] {
        assert_error(&format!("extern function {bad}\n"), "are reserved for the SAL runtime");
    }
}

#[test]
fn an_edit_argument_lends_a_linear_field_but_never_copies_it() {
    let source = |call: &str| {
        format!(
            "must record Pair\n  left: Ticket\n  right: Ticket\nend\n\nmust record Outer\n  pair: Pair\nend\n\n\
             function touch(edit ticket: Ticket)\ndo\n  ticket.id = ticket.id + 1\nend\n\n\
             function peek(ticket: Ticket) returns Int\ndo\n  return ticket.id\nend\n\n\
             function run(edit outer: Outer, edit pair: Pair, still: Pair)\ndo\n  {call}\nend\n"
        )
    };
    assert_clean(&source("touch(edit pair.left)"));
    assert_clean(&source("touch(edit outer.pair.right)"));
    assert_error(&source("touch(edit still.left)"), "immutable binding `still`");
    assert_error(&source("touch(edit pair.middle)"), "has no field `middle`");
    assert_error(&source("let copy = pair.left"), "linear `must` value `pair: Pair`");
    assert_error(&source("let copy = outer.pair.left"), "cannot copy linear field `left`");
    assert_error(&source("let _ = use(take pair.left)"), "linear");
}

#[test]
fn a_moved_record_lends_no_field() {
    let source = "must record Holder\n  ticket: Ticket\nend\n\nfunction touch(edit ticket: Ticket)\ndo\n  ticket.id = 1\nend\n\n\
                  function drop(take holder: Holder)\ndo\n  let Holder(ticket: ticket) = take holder\n  let _ = use(take ticket)\nend\n\n\
                  function run()\ndo\n  var holder = Holder(ticket: Ticket(id: 1))\n  touch(edit holder.ticket)\n  drop(take holder)\n";
    assert_clean(&format!("{source}end\n"));
    assert_error(&format!("{source}  touch(edit holder.ticket)\nend\n"), "use of moved value `holder`");
}

#[test]
fn a_library_names_the_scope_of_the_language() {
    let source = "namespace stdlib.concurrent\n  function stop(edit scope: Scope) effects [concurrent]\n  do\n    sal_rt_scope_cancel(edit scope)\n  end\n\n  \
                  extern function sal_rt_scope_cancel(edit scope: Scope) effects [concurrent]\nend\n\n\
                  namespace app\n  function run() effects [concurrent]\n  do\n    scope s do\n      stdlib::concurrent::stop(edit s)\n    end\n  end\nend\n";
    assert_clean(source);
}

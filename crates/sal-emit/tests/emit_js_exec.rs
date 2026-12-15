//! End-to-end execution tests for JS runtime contracts (`requires`/`ensures`/`old`)
//! and strict-mode JS keyword escaping via live `node`.

use sal_core::{check_module, parse_module};
use sal_emit::{EmitTarget, emit_module};

mod common;

use std::fs;
use std::process::Command;
use common::{TempDir, check_sal, node_available};

fn run_node_esm(tag: &str, js_module: &str, harness: &str) {
    common::run_node_esm(tag, js_module, harness, true);
}

#[test]
fn js_enforces_runtime_contracts_requires_ensures_old() {
    let sal = r#"
record Account
  id: Int
  balance: Int
end

function requirePos(v: Int) returns Int
  effects none
  requires v > 0
do
  return v * 2
end

function checkedReturn(tag: Int, v: Int) returns Int
  effects none
  ensures result >= 0
do
  if tag == 0
    return v
  end
  return v - 10
end

function transfer(edit from: Account, edit to: Account, amt: Int, corrupt: Bool) returns Int
  effects none
  requires from.id != to.id
  requires amt > 0
  ensures from.balance + to.balance == old(from.balance) + old(to.balance)
  ensures old(from).id == from.id
  ensures result == to.balance
do
  from.balance = from.balance - amt
  if corrupt
    to.balance = to.balance + amt + 1
  else
    to.balance = to.balance + amt
  end
  return to.balance
end

function runTransfer(fromId: Int, toId: Int, initFrom: Int, initTo: Int, amt: Int, corrupt: Bool) returns Int
  effects none
do
  let mut a = Account(id: fromId, balance: initFrom)
  let mut b = Account(id: toId, balance: initTo)
  return transfer(edit a, edit b, amt, corrupt)
end

function bumpUnit(edit acc: Account, delta: Int, early: Bool, corrupt: Bool) returns Unit
  effects none
  requires delta >= 0
  ensures acc.balance == old(acc.balance) + delta
do
  if early
    if corrupt
      acc.balance = acc.balance + delta + 1
    else
      acc.balance = acc.balance + delta
    end
    return
  end
  if corrupt
    acc.balance = acc.balance + delta - 1
  else
    acc.balance = acc.balance + delta
  end
end

function runUnit(initBal: Int, delta: Int, early: Bool, corrupt: Bool) returns Int
  effects none
do
  let mut a = Account(id: 7, balance: initBal)
  bumpUnit(edit a, delta, early, corrupt)
  return a.balance
end
"#;
    let module = check_sal(sal);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js contracts");
    run_node_esm(
        "contracts",
        &js,
        r#"
function assertEq(a, b, msg) {
  if (a !== b) throw new Error(msg + ": got " + String(a) + ", expected " + String(b));
}
function assertContractFail(fn, msg) {
  let threw = false;
  try { fn(); } catch (e) {
    if (e instanceof Error && e.message.includes("SAL contract violation")) threw = true;
    else throw new Error(msg + ": unexpected error " + e);
  }
  if (!threw) throw new Error(msg + ": expected SAL contract violation");
}
assertEq(M.requirePos(5n), 10n, "requires ok");
assertEq(M.checkedReturn(0n, 4n), 4n, "ensures early return ok");
assertEq(M.checkedReturn(1n, 15n), 5n, "ensures normal return ok");
assertEq(M.runTransfer(1n, 2n, 100n, 50n, 20n, false), 70n, "transfer old() ok");
assertEq(M.runUnit(10n, 5n, true, false), 15n, "unit early return ensures ok");
assertEq(M.runUnit(10n, 5n, false, false), 15n, "unit implicit end ensures ok");

assertContractFail(() => M.requirePos(0n), "requires fail");
assertContractFail(() => M.checkedReturn(0n, -1n), "ensures early return fail");
assertContractFail(() => M.checkedReturn(1n, 5n), "ensures normal return fail");
assertContractFail(() => M.runTransfer(1n, 1n, 100n, 50n, 20n, false), "requires same id fail");
assertContractFail(() => M.runTransfer(1n, 2n, 100n, 50n, 0n, false), "requires amt<=0 fail");
assertContractFail(() => M.runTransfer(1n, 2n, 100n, 50n, 20n, true), "ensures old() mismatch fail");
assertContractFail(() => M.runUnit(10n, -1n, false, false), "unit requires fail");
assertContractFail(() => M.runUnit(10n, 5n, true, true), "unit early ensures fail");
assertContractFail(() => M.runUnit(10n, 5n, false, true), "unit implicit end ensures fail");
"#,
    );
}

#[test]
fn js_keyword_escaping_checks_and_executes_reserved_identifiers() {
    assert!(node_available(), "node must be installed to check JS keywords");
    let js_keywords = [
        "default", "switch", "static", "const", "yield", "delete", "export", "import", "new",
        "void", "typeof", "in", "class", "break", "catch", "continue", "debugger", "enum",
        "extends", "finally", "for", "instanceof", "null", "super", "this", "throw", "try",
        "var", "with", "await", "implements", "interface", "package", "private", "protected",
        "public", "arguments", "eval",
    ];
    let dir = TempDir::new("emit_js_kw");
    let mut checked_count = 0usize;
    for kw in js_keywords {
        let src = format!(
            "record Box_{kw}\n  {kw}: Int32\nend\n\
             function {kw}({kw}: Int32) returns Int32\n  effects none\ndo\n\
               let mut b = Box_{kw}({kw}: {kw})\n\
               return b.{kw} + 1\n\
             end\n"
        );
        let Ok(parsed) = parse_module(&src) else {
            continue;
        };
        if check_module(&parsed).is_err() {
            continue;
        }
        checked_count += 1;
        let js = emit_module(&parsed, EmitTarget::Js)
            .unwrap_or_else(|e| panic!("emit JS failed for `{kw}`: {e}"));
        let path = dir.path().join(format!("kw_{kw}.mjs"));
        fs::write(&path, &js).expect("write kw mjs");
        let out = Command::new("node")
            .args(["--check"])
            .arg(&path)
            .output()
            .expect("spawn node --check");
        assert!(
            out.status.success(),
            "node --check failed for `{kw}`:\n{}\n--- JS ---\n{js}",
            String::from_utf8_lossy(&out.stderr)
        );
    }

    assert!(checked_count >= 30, "expected >=30 JS keywords checked, got {checked_count}");
    let combined = r#"
record KwRec
  default: Int
  switch: Int
  static: Int
  class: Int
end
choice KwChoice
  export(new: Int)
  import
end
function typeof(edit default: KwRec, delete: KwChoice, yield: Int) returns Int
  effects none
do
  let in: Int = default.default + default.switch + default.static + default.class + yield
  default = KwRec(default: in, switch: yield, static: 1, class: 2)
  match delete
    case export(void)
      return default.default + void
    case import
      return default.default
  end
end
function runKw() returns Int
  effects none
do
  let mut r = KwRec(default: 1, switch: 2, static: 3, class: 4)
  return typeof(edit r, export(new: 5), 6)
end
"#;
    let module = check_sal(combined);
    let js = emit_module(&module, EmitTarget::Js).expect("emit combined js keywords");
    run_node_esm(
        "kw_combined",
        &js,
        r#"
if (M.runKw() !== 21n) throw new Error("expected 21n, got " + String(M.runKw()));
"#,
    );
}

#[test]
fn js_contracts_hygiene_defeats_res_old_and_param_shadowing() {
    assert!(node_available(), "node must be installed to execute JS hygiene tests");
    let sal = "\
record HBox\n  v: Int\nend\n\
function bypassRes(sal_res: Int, bad: Bool) returns Int\n  effects none\n  ensures result == sal_res\ndo\n  if bad\n    return sal_res + 1\n  end\n  return sal_res\nend\n\
function bypassOld(edit b: HBox, bad: Bool) returns Int\n  effects none\n  ensures b.v == old(b.v) + 1\ndo\n  let sal_old_0: Int = 999\n  if bad\n    b.v = sal_old_0 + 1\n    return b.v\n  end\n  b.v = b.v + 1\n  return b.v + sal_old_0 - sal_old_0\nend\n\
function runOld(bad: Bool) returns Int\n  effects none\ndo\n  let mut b = HBox(v: 10)\n  return bypassOld(edit b, bad)\nend\n\
function bypassParam(x: Int) returns Int\n  effects none\n  ensures result > x\ndo\n  if true\n    let x: Int = -1000\n    return x + 1000\n  end\n  return x + 1\nend\n";
    let module = check_sal(sal);
    let js = emit_module(&module, EmitTarget::Js).expect("emit js hygiene");
    run_node_esm(
        "contracts_hygiene",
        &js,
        r#"
function assertFail(fn, msg) {
  let threw = false;
  try { fn(); } catch (e) { threw = e instanceof Error && e.message.includes("SAL contract violation"); }
  if (!threw) throw new Error(msg + ": expected SAL contract violation");
}
if (M.bypassRes(7n, false) !== 7n) throw new Error("res ok");
if (M.runOld(false) !== 11n) throw new Error("old ok");
if (M.bypassParam(-5n) !== 0n) throw new Error("param ok");
assertFail(() => M.bypassRes(7n, true), "bypassRes");
assertFail(() => M.runOld(true), "bypassOld");
assertFail(() => M.bypassParam(5n), "bypassParam");
"#,
    );
}

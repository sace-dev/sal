//! End to end through the real `sal` binary (`$SAL_BIN`, else `sal` next to the test's `deps`
//! directory, which `cargo build -p sal-cli` produces): the stored `stdlib/sqlite` sources check,
//! dropping a linear `Connection` or `Transaction` without `close` / `commit` / `rollback` is a
//! compile-time error, and a SAL program runs a full transaction flow through the JIT.
//!
//! Without a built `sal` these tests print why and return early. The `sal-cli` crate depends on
//! this one, so it cannot be a build dependency here.

use super::common::{TempDir, run_sal, sal_bin};
use std::path::PathBuf;

const PROBE: &str = "function sqlProbe() returns Int64 effects [io]
do
  return stdlib::sqlite::openCount()
end
";

// @sace-calls sal_bin
fn sq_sal_bin() -> Option<PathBuf> {
    sal_bin("sqlite cli", Some(("sqlProbe", PROBE)))
}

const OK_APP: &str = "function txDone(edit c: stdlib::sqlite::Connection) returns Int effects [alloc, io]
do
  match stdlib::sqlite::begin(edit c)
    case Ok(tx)
      let _ = stdlib::sqlite::commit(take tx)
      return 1
    case Err(_)
      return 0
  end
end

function connDone() returns Int effects [io]
do
  match stdlib::sqlite::openMemory()
    case Ok(conn)
      let _ = stdlib::sqlite::close(take conn)
      return 1
    case Err(_)
      return 0
  end
end
";

const LEAK_TX: &str = "function leakTx(edit c: stdlib::sqlite::Connection) returns Int effects [io]
do
  match stdlib::sqlite::begin(edit c)
    case Ok(tx)
      return 1
    case Err(_)
      return 0
  end
end
";

const LEAK_TX_EXEC: &str = "function sqlTxOf(take r: Result<stdlib::sqlite::Transaction, stdlib::sqlite::SqlError>) returns stdlib::sqlite::Transaction effects none
do
  match r
    case Ok(t)
      return t
    case Err(_)
      return stdlib::sqlite::Transaction(handle: 0)
  end
end

function leakTxAfterExec(edit c: stdlib::sqlite::Connection) returns Int effects [alloc, io]
do
  let r = stdlib::sqlite::beginImmediate(edit c)
  let mut t = sqlTxOf(take r)
  let noParams: List<stdlib::sqlite::SqlValue> = listNew()
  let _ = stdlib::sqlite::txExec(edit t, \"DELETE FROM x\", noParams)
  return 1
end
";

const LEAK_CONN: &str = "function leakConn() returns Int effects [io]
do
  match stdlib::sqlite::openMemory()
    case Ok(conn)
      return 1
    case Err(_)
      return 0
  end
end
";

const DISCARD_CONN: &str = "function discardConn(p: String) returns Int effects [io]
do
  let r = stdlib::sqlite::open(p)
  return 0
end
";

// @sace-calls sq_sal_bin
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn dropping_a_connection_or_transaction_is_a_compile_time_error() {
    let Some(bin) = sq_sal_bin() else { return };
    let (_d, ok) = TempDir::with_app("cli_ok", OK_APP);
    let (out, text) = run_sal(&bin, &["check", &ok.to_string_lossy()], None);
    assert!(out.status.success(), "stdlib/sqlite + a committed tx and a closed connection must check:\n{text}");
    let bad = [("cli_leak_tx", LEAK_TX), ("cli_leak_tx_exec", LEAK_TX_EXEC), ("cli_leak_conn", LEAK_CONN), ("cli_discard", DISCARD_CONN)];
    for (tag, src) in bad {
        let (_d, app) = TempDir::with_app(tag, src);
        let (out, text) = run_sal(&bin, &["check", &app.to_string_lossy()], None);
        assert!(!out.status.success(), "{tag}: a leaked `must record` must not check:\n{text}");
        assert!(text.contains("linear `must` value"), "{tag}: the error must be the linearity one:\n{text}");
    }
}

const FLOW: &str = "function sqlConnOf(take r: Result<stdlib::sqlite::Connection, stdlib::sqlite::SqlError>) returns stdlib::sqlite::Connection effects none
do
  match r
    case Ok(c)
      return c
    case Err(_)
      return stdlib::sqlite::Connection(handle: 0)
  end
end

function sqlTxOf(take r: Result<stdlib::sqlite::Transaction, stdlib::sqlite::SqlError>) returns stdlib::sqlite::Transaction effects none
do
  match r
    case Ok(t)
      return t
    case Err(_)
      return stdlib::sqlite::Transaction(handle: 0)
  end
end

function sqlFlow() returns Int64 effects [alloc, io]
do
  let r0 = stdlib::sqlite::openMemory()
  let mut c = sqlConnOf(take r0)
  let mut total: Int64 = 0
  let _ = stdlib::sqlite::execSimple(edit c, \"CREATE TABLE t (x INTEGER)\")
  let r1 = stdlib::sqlite::begin(edit c)
  let mut t = sqlTxOf(take r1)
  let mut ps: List<stdlib::sqlite::SqlValue> = listNew()
  listPush(ps, stdlib::sqlite::SqlValue::Int(value: 41))
  let _ = stdlib::sqlite::txExec(edit t, \"INSERT INTO t VALUES (?1 + 1)\", ps)
  let _ = stdlib::sqlite::commit(take t)
  let noParams: List<stdlib::sqlite::SqlValue> = listNew()
  match stdlib::sqlite::query(edit c, \"SELECT x FROM t\", noParams)
    case Ok(table)
      match stdlib::sqlite::cellAt(table, 0, 0)
        case Ok(v)
          total = unwrapOr(stdlib::sqlite::asInt(v), -1000)
        case Err(_)
          total = -10
      end
    case Err(_)
      total = -20
  end
  let _ = stdlib::sqlite::close(take c)
  return total * 1000 + stdlib::sqlite::openCount()
end
";

// @sace-calls sq_sal_bin
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn a_sal_program_runs_a_transaction_through_the_jit() {
    let Some(bin) = sq_sal_bin() else { return };
    let (_d, app) = TempDir::with_app("cli_flow", FLOW);
    let (out, text) = run_sal(&bin, &["run", &app.to_string_lossy(), "sqlFlow"], None);
    assert!(out.status.success(), "{text}");
    assert!(text.contains("sqlFlow([]) = 42000"), "42 committed, zero handles left: {text}");
}

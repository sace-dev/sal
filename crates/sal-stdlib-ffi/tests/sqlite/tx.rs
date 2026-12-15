//! Transaction rules: commit persists, rollback reverts completely, no nesting, no statement
//! bypasses an open transaction, no transaction-control SQL, and closing a connection under an
//! open transaction rolls it back without leaving a dangling handle.

use super::common::TempDir;
use super::{sq_call, sq_exec, sq_exec_ok, sq_last_error, sq_memory, sq_open, sq_query, sq_row, sq_rows, sq_serial, sq_text};
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, ERR_SQL};
use sal_stdlib_ffi::sqlite::conn::{SQL_OPEN_READ_WRITE, sal_std_sqlite_close};
use sal_stdlib_ffi::sqlite::exec::{sal_std_sqlite_query, sal_std_sqlite_tx_exec, sal_std_sqlite_tx_query};
use sal_stdlib_ffi::sqlite::result::sal_std_sqlite_result_free;
use sal_stdlib_ffi::sqlite::tx::{sal_std_sqlite_tx_begin, sal_std_sqlite_tx_commit, sal_std_sqlite_tx_rollback};
use sal_stdlib_ffi::sqlite::{SQL_KIND_TX_ACTIVE, sal_std_sqlite_last_error_kind, sal_std_sqlite_open_count};

/// Begins a transaction that must start.
fn sq_begin(conn: i64, immediate: i64) -> i64 {
    let (status, tx) = sq_call(|o| sal_std_sqlite_tx_begin(conn, immediate, o));
    assert_eq!(status, ERR_OK, "begin: {}", sq_last_error(conn));
    tx
}

/// `tx_exec` with no parameters: `(status, changes)`.
fn sq_tx_exec(tx: i64, sql: &str) -> (i32, i64) {
    sq_call(|o| sal_std_sqlite_tx_exec(tx, sq_text(sql), 0, o))
}

/// The rows of a `tx_query` with no parameters (the set is freed).
fn sq_tx_query(tx: i64, sql: &str) -> Vec<Vec<String>> {
    let (status, res) = sq_call(|o| sal_std_sqlite_tx_query(tx, sq_text(sql), 0, o));
    assert_eq!(status, ERR_OK, "{sql}");
    let rows = sq_rows(res);
    assert_eq!(sal_std_sqlite_result_free(res), ERR_OK);
    rows
}

#[test]
fn commit_persists_and_rollback_reverts_completely() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    sq_exec_ok(conn, "CREATE TABLE acct (id INTEGER PRIMARY KEY, bal INTEGER NOT NULL)");
    let tx = sq_begin(conn, 0);
    assert_eq!(sq_tx_exec(tx, "INSERT INTO acct VALUES (1, 100), (2, 50)"), (ERR_OK, 2));
    assert_eq!(sq_tx_query(tx, "SELECT sum(bal) FROM acct"), vec![sq_row(&["150"])], "a transaction sees its own writes");
    assert_eq!(sal_std_sqlite_tx_commit(tx), ERR_OK);
    assert_eq!(sq_query(conn, "SELECT sum(bal) FROM acct"), vec![sq_row(&["150"])], "committed rows persist");
    let tx = sq_begin(conn, 1);
    assert_eq!(sq_tx_exec(tx, "UPDATE acct SET bal = bal - 30 WHERE id = 1"), (ERR_OK, 1));
    assert_eq!(sq_tx_exec(tx, "INSERT INTO acct VALUES (3, 999)"), (ERR_OK, 1));
    assert_eq!(sq_tx_exec(tx, "DELETE FROM acct WHERE id = 2"), (ERR_OK, 1));
    assert_eq!(sq_tx_query(tx, "SELECT count(*), sum(bal) FROM acct"), vec![sq_row(&["2", "1069"])]);
    assert_eq!(sal_std_sqlite_tx_rollback(tx), ERR_OK);
    assert_eq!(
        sq_query(conn, "SELECT id, bal FROM acct ORDER BY id"),
        vec![sq_row(&["1", "100"]), sq_row(&["2", "50"])],
        "rollback reverts every write"
    );
    let enders: [extern "C" fn(i64) -> i32; 2] = [sal_std_sqlite_tx_commit, sal_std_sqlite_tx_rollback];
    for end in enders {
        assert_eq!(end(tx), ERR_INVALID_HANDLE, "a transaction ends exactly once");
    }
    assert_eq!(sq_tx_exec(tx, "SELECT 1").0, ERR_INVALID_HANDLE, "stale transaction");
    let tx = sq_begin(conn, 0);
    assert_eq!(sq_tx_exec(tx, "INSERT INTO acct VALUES (2, 1)").0, ERR_SQL, "constraint inside a transaction");
    assert_eq!(sq_tx_exec(tx, "INSERT INTO acct VALUES (4, 4)"), (ERR_OK, 1), "a failed statement keeps the transaction");
    assert_eq!(sal_std_sqlite_tx_commit(tx), ERR_OK);
    assert_eq!(sq_query(conn, "SELECT count(*) FROM acct"), vec![sq_row(&["3"])]);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base, "zero leaked handles");
}

#[test]
fn nesting_bypass_and_transaction_sql_are_rejected() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    sq_exec_ok(conn, "CREATE TABLE t (x INTEGER)");
    for sql in ["BEGIN", "begin immediate", "  -- sneaky\n COMMIT", "/* c */ ROLLBACK", "SAVEPOINT s", "RELEASE s", "END"] {
        assert_eq!(sq_exec(conn, sql).0, ERR_INVALID_ARG, "{sql:?} on a connection");
    }
    let tx = sq_begin(conn, 0);
    let (status, second) = sq_call(|o| sal_std_sqlite_tx_begin(conn, 0, o));
    assert_eq!((status, second), (ERR_SQL, 0), "no nested transactions");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_TX_ACTIVE);
    assert_eq!(sq_exec(conn, "INSERT INTO t VALUES (1)").0, ERR_SQL, "plain exec cannot bypass an open transaction");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_TX_ACTIVE);
    assert!(sq_last_error(conn).contains("txExec"), "{}", sq_last_error(conn));
    let (status, _) = sq_call(|o| sal_std_sqlite_query(conn, sq_text("SELECT 1"), 0, o));
    assert_eq!(status, ERR_SQL, "plain query cannot bypass an open transaction");
    for sql in ["COMMIT", "rollback", "BEGIN", "SAVEPOINT x", "END TRANSACTION"] {
        assert_eq!(sq_tx_exec(tx, sql).0, ERR_INVALID_ARG, "{sql:?} inside a transaction");
    }
    assert_eq!(sq_tx_exec(tx, "INSERT INTO t VALUES (2)"), (ERR_OK, 1), "the transaction is still usable");
    assert_eq!(sal_std_sqlite_tx_commit(tx), ERR_OK);
    assert_eq!(sq_query(conn, "SELECT x FROM t"), vec![sq_row(&["2"])]);
    let tx = sq_begin(conn, 1);
    assert_eq!(sal_std_sqlite_tx_rollback(tx), ERR_OK, "an empty immediate transaction");
    assert_eq!(sq_exec_ok(conn, "INSERT INTO t VALUES (3)"), 1, "the connection is free again");
    assert_eq!(sal_std_sqlite_tx_begin(conn, 0, None), ERR_INVALID_ARG, "null out-param");
    assert_eq!(sq_exec_ok(conn, "INSERT INTO t VALUES (4)"), 1, "a null out-param began nothing");
    assert_eq!(sq_call(|o| sal_std_sqlite_tx_begin(999_999, 0, o)).0, ERR_INVALID_HANDLE);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn closing_under_an_open_transaction_rolls_back_and_never_dangles() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let dir = TempDir::new("txclose");
    let path = dir.join("c.db");
    let conn = sq_open(&path, SQL_OPEN_READ_WRITE);
    sq_exec_ok(conn, "CREATE TABLE t (x INTEGER)");
    let tx = sq_begin(conn, 0);
    assert_eq!(sq_tx_exec(tx, "INSERT INTO t VALUES (1)"), (ERR_OK, 1));
    assert_eq!(sal_std_sqlite_close(conn), ERR_SQL, "close is rejected while a transaction is open");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_TX_ACTIVE);
    assert_eq!(sal_std_sqlite_open_count(), base + 1, "only the transaction handle is left");
    assert_eq!(sq_exec(conn, "SELECT 1").0, ERR_INVALID_HANDLE, "the connection is closed");
    assert_eq!(sq_tx_exec(tx, "INSERT INTO t VALUES (2)").0, ERR_SQL, "the orphaned transaction runs nothing");
    assert_eq!(sal_std_sqlite_tx_commit(tx), ERR_SQL, "it cannot commit: it was rolled back");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_TX_ACTIVE);
    assert_eq!(sal_std_sqlite_open_count(), base, "the commit attempt consumed the handle");
    let again = sq_open(&path, SQL_OPEN_READ_WRITE);
    assert_eq!(sq_query(again, "SELECT count(*) FROM t"), vec![sq_row(&["0"])], "the open transaction was rolled back");
    let tx = sq_begin(again, 1);
    assert_eq!(sq_tx_exec(tx, "INSERT INTO t VALUES (5)"), (ERR_OK, 1));
    assert_eq!(sal_std_sqlite_close(again), ERR_SQL);
    assert_eq!(sal_std_sqlite_tx_rollback(tx), ERR_OK, "rolling back an orphaned transaction succeeds");
    assert_eq!(sal_std_sqlite_open_count(), base);
    let last = sq_open(&path, SQL_OPEN_READ_WRITE);
    assert_eq!(sq_query(last, "SELECT count(*) FROM t"), vec![sq_row(&["0"])]);
    assert_eq!(sal_std_sqlite_close(last), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base, "zero leaked handles");
}

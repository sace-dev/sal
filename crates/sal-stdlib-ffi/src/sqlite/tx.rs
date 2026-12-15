//! `stdlib::sqlite` transactions behind the linear SAL record `Transaction`.

use super::conn::{CONNS, conn_lock, conn_shared};
use super::{SqlFail, sql_fail_of};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, HandleTable};

/// Every open transaction: its handle maps to its connection's handle.
pub(crate) static TXS: HandleTable<i64> = HandleTable::new();

// @sace-calls conn_shared
// @sace-calls conn_lock
// @sace-calls fail
// @sace-calls tx_rule
// @sace-calls sql_fail_of
/// Starts a transaction on `conn`: `BEGIN DEFERRED` (`immediate == 0`) or `BEGIN IMMEDIATE`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_tx_begin(conn: i64, immediate: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(shared) = conn_shared(conn) else { return ERR_INVALID_HANDLE };
    let mut entry = conn_lock(&shared);
    if entry.active_tx != 0 || !entry.db.is_autocommit() {
        return entry.fail(&SqlFail::tx_rule("a transaction is already open on this connection (no nesting)"));
    }
    let sql = if immediate == 0 { "BEGIN DEFERRED" } else { "BEGIN IMMEDIATE" };
    if let Err(err) = entry.db.execute_batch(sql) {
        return entry.fail(&sql_fail_of(&err));
    }
    let status = TXS.insert_out(conn, slot);
    if status == ERR_OK {
        entry.active_tx = *slot;
    } else {
        let _ = entry.db.execute_batch("ROLLBACK");
    }
    status
}

// @sace-calls conn_lock
// @sace-calls fail
// @sace-calls tx_rule
// @sace-calls sql_fail_of
/// Ends transaction `tx` with `COMMIT` (`commit`) or `ROLLBACK`; the handle is gone afterwards.
fn sql_tx_end(tx: i64, commit: bool) -> i32 {
    let Some(conn) = TXS.remove(tx) else { return ERR_INVALID_HANDLE };
    let Some(shared) = CONNS.with(conn, std::sync::Arc::clone) else {
        return if commit {
            SqlFail::tx_rule("transaction was rolled back when its connection was closed").status()
        } else {
            ERR_OK
        };
    };
    let mut entry = conn_lock(&shared);
    if entry.active_tx != tx {
        return if commit { entry.fail(&SqlFail::tx_rule("transaction was already rolled back by the engine")) } else { ERR_OK };
    }
    entry.active_tx = 0;
    let Err(err) = entry.db.execute_batch(if commit { "COMMIT" } else { "ROLLBACK" }) else { return ERR_OK };
    if !entry.db.is_autocommit() {
        let _ = entry.db.execute_batch("ROLLBACK");
    }
    if !commit && entry.db.is_autocommit() {
        return ERR_OK;
    }
    entry.fail(&sql_fail_of(&err))
}

// @sace-calls sql_tx_end
/// Commits and consumes transaction `tx`. On failure the transaction is rolled back.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_tx_commit(tx: i64) -> i32 {
    sql_tx_end(tx, true)
}

// @sace-calls sql_tx_end
/// Rolls back and consumes transaction `tx`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_tx_rollback(tx: i64) -> i32 {
    sql_tx_end(tx, false)
}

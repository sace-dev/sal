//! `stdlib::sqlite` connections behind the linear SAL record `Connection`.

use super::{SqlFail, sql_fail_of};
use crate::ffi_helpers::{put_str, read_name};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, HandleTable};
use rusqlite::{Connection, OpenFlags};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::time::Duration;

/// `flags` of [`sal_std_sqlite_open`]: read-write file database, created if missing.
pub const SQL_OPEN_READ_WRITE: i64 = 0;

/// `flags` of [`sal_std_sqlite_open`]: existing file database, read-only.
pub const SQL_OPEN_READ_ONLY: i64 = 1;

/// `flags` of [`sal_std_sqlite_open`]: private in-memory database (the path is ignored).
pub const SQL_OPEN_MEMORY: i64 = 2;

/// How long a file connection waits for a lock before failing with `SQL_KIND_BUSY`.
pub const SQL_BUSY_TIMEOUT: Duration = Duration::from_secs(5);

/// One open connection.
pub(crate) struct ConnEntry {
    pub(crate) db: Connection,
    /// The handle of the open transaction (`0`: none).
    pub(crate) active_tx: i64,
    /// The message of the last failure on this connection (empty: none yet).
    pub(crate) last_error: String,
}

impl ConnEntry {
    // @sace-calls status
    /// Records `fail` as this connection's last error; returns its status.
    pub(crate) fn fail(&mut self, fail: &SqlFail) -> i32 {
        self.last_error.clone_from(&fail.message);
        fail.status()
    }
}

/// A connection shared between the table and in-flight calls.
pub(crate) type SharedConn = Arc<Mutex<ConnEntry>>;

/// Every open connection.
pub(crate) static CONNS: HandleTable<SharedConn> = HandleTable::new();

/// The lock of `entry`, recovering from poisoning.
pub(crate) fn conn_lock(entry: &Mutex<ConnEntry>) -> MutexGuard<'_, ConnEntry> {
    entry.lock().unwrap_or_else(PoisonError::into_inner)
}

/// The connection behind handle `conn`.
pub(crate) fn conn_shared(conn: i64) -> Option<SharedConn> {
    CONNS.with(conn, Arc::clone)
}

/// Applies the per-mode pragmas.
fn sql_configure(db: &Connection, flags: i64) -> rusqlite::Result<()> {
    db.execute_batch("PRAGMA foreign_keys = ON;")?;
    if flags != SQL_OPEN_MEMORY {
        db.busy_timeout(SQL_BUSY_TIMEOUT)?;
    }
    if flags == SQL_OPEN_READ_WRITE {
        let _mode: String = db.query_row("PRAGMA journal_mode = WAL", [], |row| row.get(0))?;
    }
    Ok(())
}

// @sace-calls sql_configure
// @sace-calls sql_fail_of
// @sace-calls bad_arg
/// Opens and configures a database (`path` is `None` for a missing or malformed path).
fn sql_open(path: Option<String>, flags: i64) -> Result<Connection, SqlFail> {
    let db = match flags {
        SQL_OPEN_MEMORY => Connection::open_in_memory(),
        SQL_OPEN_READ_WRITE | SQL_OPEN_READ_ONLY => {
            let path = path.ok_or_else(|| SqlFail::bad_arg("database path must be a non-empty string without NUL"))?;
            let path = if path.starts_with("file:") { format!("./{path}") } else { path };
            let mode = if flags == SQL_OPEN_READ_ONLY {
                OpenFlags::SQLITE_OPEN_READ_ONLY
            } else {
                OpenFlags::SQLITE_OPEN_READ_WRITE | OpenFlags::SQLITE_OPEN_CREATE
            };
            Connection::open_with_flags(path, mode | OpenFlags::SQLITE_OPEN_NO_MUTEX)
        }
        _ => return Err(SqlFail::bad_arg("open flags must be 0 (read-write), 1 (read-only) or 2 (memory)")),
    }
    .map_err(|e| sql_fail_of(&e))?;
    sql_configure(&db, flags).map_err(|e| sql_fail_of(&e))?;
    Ok(db)
}

// @sace-calls sql_open
// @sace-calls read_name
// @sace-calls status
/// Opens the database at the SAL `String` `path` in mode `flags` (`SQL_OPEN_*`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_open(path: i64, flags: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let path = if flags == SQL_OPEN_MEMORY { None } else { read_name(path) };
    match sql_open(path, flags) {
        Ok(db) => CONNS.insert_out(Arc::new(Mutex::new(ConnEntry { db, active_tx: 0, last_error: String::new() })), slot),
        Err(fail) => fail.status(),
    }
}

// @sace-calls conn_lock
// @sace-calls tx_rule
/// Closes a connection, rolling back any open transaction first.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_close(conn: i64) -> i32 {
    let Some(shared) = CONNS.remove(conn) else { return ERR_INVALID_HANDLE };
    let mut entry = conn_lock(&shared);
    if entry.active_tx == 0 {
        return ERR_OK;
    }
    entry.active_tx = 0;
    let _ = entry.db.execute_batch("ROLLBACK");
    SqlFail::tx_rule("connection closed while a transaction was open: the transaction was rolled back").status()
}

// @sace-calls conn_shared
// @sace-calls conn_lock
/// The rowid of the last successful `INSERT` on the connection (`0` if none).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_last_insert_rowid(conn: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(shared) = conn_shared(conn) else { return ERR_INVALID_HANDLE };
    *slot = conn_lock(&shared).db.last_insert_rowid();
    ERR_OK
}

// @sace-calls conn_shared
// @sace-calls conn_lock
// @sace-calls put_str
/// The engine message of the connection's last failure as a fresh SAL `String` (empty: none).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_last_error(conn: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(shared) = conn_shared(conn) else { return ERR_INVALID_HANDLE };
    let text = conn_lock(&shared).last_error.clone();
    put_str(slot, &text)
}

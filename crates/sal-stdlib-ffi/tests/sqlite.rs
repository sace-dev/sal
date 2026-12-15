//! Wave 3C `stdlib::sqlite` exports against real databases: WAL file databases with enforced
//! foreign keys, persistence across reopen, read-only connections, typed parameters and cells,
//! SQL-injection resistance, and zero leaked handles (`sal_std_sqlite_open_count`).
//!
//! Strings and bytes live on the real `sal-native` runtime (`common::link_runtime`). Handle
//! tables are process-wide, so the tests run one at a time under [`sq_serial`].
//! Transaction rules live in `sqlite/tx.rs`, value round trips in `sqlite/values.rs` and the
//! `sal` CLI checks (linear `Connection` / `Transaction`) in `sqlite/cli.rs`.

use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_NOT_FOUND, ERR_OK, ERR_SQL};
use sal_stdlib_ffi::rt_bridge::read_sal_str;
use sal_stdlib_ffi::sqlite::conn::{
    SQL_OPEN_MEMORY, SQL_OPEN_READ_ONLY, SQL_OPEN_READ_WRITE, sal_std_sqlite_close, sal_std_sqlite_last_error,
    sal_std_sqlite_last_insert_rowid, sal_std_sqlite_open,
};
use sal_stdlib_ffi::sqlite::exec::{sal_std_sqlite_exec, sal_std_sqlite_query};
use sal_stdlib_ffi::sqlite::params::{sal_std_sqlite_params_free, sal_std_sqlite_params_new, sal_std_sqlite_params_push_int, sal_std_sqlite_params_push_text};
use sal_stdlib_ffi::sqlite::result::{
    sal_std_sqlite_cell_int, sal_std_sqlite_cell_text, sal_std_sqlite_col_count, sal_std_sqlite_result_free, sal_std_sqlite_row_count,
};
use sal_stdlib_ffi::sqlite::{SQL_KIND_CONSTRAINT, SQL_KIND_SQL, sal_std_sqlite_last_error_kind, sal_std_sqlite_open_count};
use common::TempDir;
use std::path::Path;
use std::sync::{Mutex, MutexGuard, PoisonError};

#[path = "sqlite/cli.rs"]
mod cli;

mod common;

#[path = "sqlite/tx.rs"]
mod tx;

#[path = "sqlite/values.rs"]
mod values;

/// Serializes the tests: handle counts are process-wide.
fn sq_serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    common::link_runtime();
    LOCK.lock().unwrap_or_else(PoisonError::into_inner)
}

// @sace-calls sal_str
/// A SAL `String` handle on the real runtime.
fn sq_text(s: &str) -> i64 {
    common::sal_str(s)
}

// @sace-calls call_out
/// Runs an FFI call with an out-param: `(status, value)`.
fn sq_call(f: impl FnOnce(Option<&mut i64>) -> i32) -> (i32, i64) {
    common::call_out(f)
}

/// Opens `path` in mode `flags`, asserting success.
fn sq_open(path: &Path, flags: i64) -> i64 {
    let (status, h) = sq_call(|o| sal_std_sqlite_open(sq_text(path.to_str().expect("UTF-8 path")), flags, o));
    assert_eq!(status, ERR_OK, "open {} flags {flags}", path.display());
    h
}

/// An in-memory connection.
fn sq_memory() -> i64 {
    let (status, h) = sq_call(|o| sal_std_sqlite_open(0, SQL_OPEN_MEMORY, o));
    assert_eq!(status, ERR_OK);
    h
}

/// `exec` with no parameters: `(status, changes)`.
fn sq_exec(conn: i64, sql: &str) -> (i32, i64) {
    sq_call(|o| sal_std_sqlite_exec(conn, sq_text(sql), 0, o))
}

/// `exec` that must succeed; the changed-row count.
fn sq_exec_ok(conn: i64, sql: &str) -> i64 {
    let (status, n) = sq_exec(conn, sql);
    assert_eq!(status, ERR_OK, "{sql}: {}", sq_last_error(conn));
    n
}

/// The connection's last error message.
fn sq_last_error(conn: i64) -> String {
    let (status, h) = sq_call(|o| sal_std_sqlite_last_error(conn, o));
    assert_eq!(status, ERR_OK);
    read_sal_str(h).expect("error text")
}

/// A result set as text: one `Vec<String>` per row (`int` and `text` cells only).
fn sq_rows(res: i64) -> Vec<Vec<String>> {
    let (s1, rows) = sq_call(|o| sal_std_sqlite_row_count(res, o));
    let (s2, cols) = sq_call(|o| sal_std_sqlite_col_count(res, o));
    assert_eq!((s1, s2), (ERR_OK, ERR_OK));
    let mut out = Vec::new();
    for r in 0..rows {
        let mut line = Vec::new();
        for c in 0..cols {
            let (status, v) = sq_call(|o| sal_std_sqlite_cell_int(res, r, c, o));
            if status == ERR_OK {
                line.push(v.to_string());
            } else {
                let (status, h) = sq_call(|o| sal_std_sqlite_cell_text(res, r, c, o));
                assert_eq!(status, ERR_OK, "cell {r},{c} is int or text");
                line.push(read_sal_str(h).expect("text"));
            }
        }
        out.push(line);
    }
    out
}

/// Runs `sql` with no parameters through `query` and returns its rows (the set is freed).
fn sq_query(conn: i64, sql: &str) -> Vec<Vec<String>> {
    let (status, res) = sq_call(|o| sal_std_sqlite_query(conn, sq_text(sql), 0, o));
    assert_eq!(status, ERR_OK, "{sql}: {}", sq_last_error(conn));
    let rows = sq_rows(res);
    assert_eq!(sal_std_sqlite_result_free(res), ERR_OK);
    rows
}

/// One row of strings.
fn sq_row(cells: &[&str]) -> Vec<String> {
    cells.iter().map(|s| (*s).to_owned()).collect()
}

#[test]
fn file_database_uses_wal_and_enforces_foreign_keys() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let dir = TempDir::new("fk");
    let conn = sq_open(&dir.join("fk.db"), SQL_OPEN_READ_WRITE);
    assert_eq!(sq_query(conn, "PRAGMA journal_mode"), vec![sq_row(&["wal"])]);
    assert_eq!(sq_query(conn, "PRAGMA foreign_keys"), vec![sq_row(&["1"])]);
    assert_eq!(sq_query(conn, "PRAGMA busy_timeout"), vec![sq_row(&["5000"])]);
    sq_exec_ok(conn, "CREATE TABLE parent (id INTEGER PRIMARY KEY, name TEXT NOT NULL)");
    sq_exec_ok(conn, "CREATE TABLE child (id INTEGER PRIMARY KEY, parent_id INTEGER NOT NULL REFERENCES parent(id))");
    assert_eq!(sq_exec_ok(conn, "INSERT INTO parent (id, name) VALUES (7, 'p')"), 1);
    assert_eq!(sq_call(|o| sal_std_sqlite_last_insert_rowid(conn, o)), (ERR_OK, 7));
    assert_eq!(sq_exec_ok(conn, "INSERT INTO child (parent_id) VALUES (7)"), 1);
    assert_eq!(sq_exec(conn, "INSERT INTO child (parent_id) VALUES (99)").0, ERR_SQL, "dangling foreign key");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_CONSTRAINT);
    assert!(sq_last_error(conn).contains("FOREIGN KEY"), "{}", sq_last_error(conn));
    assert_eq!(sq_exec(conn, "DELETE FROM parent WHERE id = 7").0, ERR_SQL, "parent still referenced");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_CONSTRAINT);
    assert_eq!(sq_exec(conn, "INSERT INTO parent (id, name) VALUES (8, NULL)").0, ERR_SQL, "NOT NULL");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_CONSTRAINT);
    assert_eq!(sq_exec(conn, "INSERT INTO parent (id, name) VALUES (7, 'dup')").0, ERR_SQL, "PRIMARY KEY");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_CONSTRAINT);
    assert_eq!(sq_query(conn, "SELECT count(*) FROM child"), vec![sq_row(&["1"])]);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_close(conn), ERR_INVALID_HANDLE, "double close");
    assert_eq!(sal_std_sqlite_open_count(), base, "zero leaked handles");
}

#[test]
fn file_database_persists_and_read_only_rejects_writes() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let dir = TempDir::new("persist");
    let path = dir.join("p.db");
    assert_eq!(sq_call(|o| sal_std_sqlite_open(sq_text(path.to_str().expect("path")), SQL_OPEN_READ_ONLY, o)).0, ERR_NOT_FOUND);
    let conn = sq_open(&path, SQL_OPEN_READ_WRITE);
    sq_exec_ok(conn, "CREATE TABLE kv (k TEXT PRIMARY KEY, v INTEGER)");
    let p = sal_std_sqlite_params_new();
    assert_eq!(sal_std_sqlite_params_push_text(p, sq_text("answer")), ERR_OK);
    assert_eq!(sal_std_sqlite_params_push_int(p, 42), ERR_OK);
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, sq_text("INSERT INTO kv VALUES (?1, ?2)"), p, o)), (ERR_OK, 1));
    assert_eq!(sal_std_sqlite_params_free(p), ERR_OK);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    let again = sq_open(&path, SQL_OPEN_READ_WRITE);
    assert_eq!(sq_query(again, "SELECT k, v FROM kv"), vec![sq_row(&["answer", "42"])], "persisted across reopen");
    let reader = sq_open(&path, SQL_OPEN_READ_ONLY);
    assert_eq!(sq_query(reader, "SELECT v FROM kv WHERE k = 'answer'"), vec![sq_row(&["42"])]);
    assert_eq!(sq_query(reader, "PRAGMA foreign_keys"), vec![sq_row(&["1"])]);
    assert_eq!(sq_exec(reader, "INSERT INTO kv VALUES ('x', 1)").0, ERR_SQL, "read-only rejects writes");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_SQL);
    assert!(sq_last_error(reader).contains("readonly"), "{}", sq_last_error(reader));
    assert_eq!(sq_exec(reader, "DROP TABLE kv").0, ERR_SQL);
    assert_eq!(sq_query(again, "SELECT count(*) FROM kv"), vec![sq_row(&["1"])], "nothing was written");
    for h in [reader, again] {
        assert_eq!(sal_std_sqlite_close(h), ERR_OK);
    }
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn open_rejects_bad_arguments() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let dir = TempDir::new("badopen");
    let path = sq_text(dir.join("x.db").to_str().expect("path"));
    assert_eq!(sal_std_sqlite_open(path, SQL_OPEN_READ_WRITE, None), ERR_INVALID_ARG, "null out-param");
    assert!(!dir.join("x.db").exists(), "nothing was created for a null out-param");
    for flags in [-1, 3, i64::MAX] {
        assert_eq!(sq_call(|o| sal_std_sqlite_open(path, flags, o)).0, ERR_INVALID_ARG, "flags {flags}");
    }
    assert_eq!(sq_call(|o| sal_std_sqlite_open(sq_text(""), SQL_OPEN_READ_WRITE, o)).0, ERR_INVALID_ARG, "empty path");
    assert_eq!(sq_call(|o| sal_std_sqlite_open(0, SQL_OPEN_READ_WRITE, o)).0, ERR_INVALID_ARG, "not a string handle");
    let missing = sq_text(dir.join("no/such/dir.db").to_str().expect("path"));
    assert_eq!(sq_call(|o| sal_std_sqlite_open(missing, SQL_OPEN_READ_WRITE, o)).0, ERR_NOT_FOUND);
    let uri = sq_text(&format!("file:{}?mode=memory", dir.join("u.db").display()));
    let (status, conn) = sq_call(|o| sal_std_sqlite_open(uri, SQL_OPEN_READ_WRITE, o));
    assert_eq!(status, ERR_NOT_FOUND, "URI syntax is a plain (missing-directory) path, never a URI");
    assert_eq!(conn, 0);
    for stale in [0, -1, 999_999] {
        assert_eq!(sal_std_sqlite_close(stale), ERR_INVALID_HANDLE);
        assert_eq!(sq_call(|o| sal_std_sqlite_last_insert_rowid(stale, o)).0, ERR_INVALID_HANDLE);
        assert_eq!(sq_call(|o| sal_std_sqlite_last_error(stale, o)).0, ERR_INVALID_HANDLE);
    }
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn bound_text_is_data_never_sql() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    sq_exec_ok(conn, "CREATE TABLE users (id INTEGER PRIMARY KEY, name TEXT)");
    for payload in ["'; DROP TABLE users; --", "x' OR '1'='1", "\"; DELETE FROM users; --", "Robert'); DROP TABLE users;--"] {
        let p = sal_std_sqlite_params_new();
        assert_eq!(sal_std_sqlite_params_push_text(p, sq_text(payload)), ERR_OK);
        assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, sq_text("INSERT INTO users (name) VALUES (?)"), p, o)), (ERR_OK, 1));
        let (status, res) = sq_call(|o| sal_std_sqlite_query(conn, sq_text("SELECT name FROM users WHERE name = ?1"), p, o));
        assert_eq!(status, ERR_OK);
        assert_eq!(sq_rows(res), vec![sq_row(&[payload])], "stored and matched literally");
        assert_eq!(sal_std_sqlite_result_free(res), ERR_OK);
        assert_eq!(sal_std_sqlite_params_free(p), ERR_OK);
    }
    assert_eq!(sq_query(conn, "SELECT count(*) FROM users"), vec![sq_row(&["4"])], "the table survived");
    assert_eq!(sq_exec(conn, "SELECT 1; DROP TABLE users").0, ERR_INVALID_ARG, "one statement per call");
    assert_eq!(sq_query(conn, "SELECT count(*) FROM sqlite_schema WHERE name = 'users'"), vec![sq_row(&["1"])]);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn concurrent_writers_share_a_wal_database() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let dir = TempDir::new("threads");
    let path = dir.join("t.db");
    let setup = sq_open(&path, SQL_OPEN_READ_WRITE);
    sq_exec_ok(setup, "CREATE TABLE hits (worker INTEGER, n INTEGER)");
    let workers: Vec<_> = (0..4_i64)
        .map(|w| {
            let path = path.clone();
            std::thread::spawn(move || {
                let conn = sq_open(&path, SQL_OPEN_READ_WRITE);
                for n in 0..50 {
                    assert_eq!(sq_exec_ok(conn, &format!("INSERT INTO hits VALUES ({w}, {n})")), 1);
                }
                assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
            })
        })
        .collect();
    for w in workers {
        w.join().expect("worker thread");
    }
    assert_eq!(sq_query(setup, "SELECT count(*), count(DISTINCT worker) FROM hits"), vec![sq_row(&["200", "4"])]);
    assert_eq!(sal_std_sqlite_close(setup), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn jit_registry_lists_every_sqlite_export_once() {
    let names: Vec<&str> = sal_stdlib_ffi::stdlib_jit_symbols().iter().map(|(n, _)| *n).collect();
    let ours: Vec<&str> = names.iter().copied().filter(|n| n.starts_with("sal_std_sqlite_")).collect();
    assert_eq!(ours.len(), 29, "{ours:?}");
    for n in &ours {
        assert_eq!(names.iter().filter(|m| *m == n).count(), 1, "{n} is registered once");
    }
    assert!(sal_stdlib_ffi::stdlib_jit_symbols().iter().all(|(_, p)| !p.is_null()));
}

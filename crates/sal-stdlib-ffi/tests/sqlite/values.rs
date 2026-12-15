//! Typed values: all five `SqlValue` kinds round-trip exactly (`Int64::MIN` / `MAX`, float edge
//! values, UTF-8 text with `NUL`, blobs with `0x00` / `0xFF`), typed accessors refuse the wrong
//! kind, and bad parameter lists, statements and result handles fail cleanly.

use super::{sq_call, sq_exec, sq_exec_ok, sq_last_error, sq_memory, sq_serial, sq_text};
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_NOT_FOUND, ERR_OK, ERR_SQL};
use sal_stdlib_ffi::rt_bridge::{make_sal_bytes, read_sal_bytes, read_sal_str};
use sal_stdlib_ffi::sqlite::conn::sal_std_sqlite_close;
use sal_stdlib_ffi::sqlite::exec::{sal_std_sqlite_exec, sal_std_sqlite_query};
use sal_stdlib_ffi::sqlite::params::{
    sal_std_sqlite_params_free, sal_std_sqlite_params_new, sal_std_sqlite_params_push_blob, sal_std_sqlite_params_push_float,
    sal_std_sqlite_params_push_int, sal_std_sqlite_params_push_null, sal_std_sqlite_params_push_text,
};
use sal_stdlib_ffi::sqlite::result::{
    sal_std_sqlite_cell_blob, sal_std_sqlite_cell_float, sal_std_sqlite_cell_int, sal_std_sqlite_cell_kind, sal_std_sqlite_cell_text,
    sal_std_sqlite_col_count, sal_std_sqlite_col_name, sal_std_sqlite_result_free, sal_std_sqlite_row_count,
};
use sal_stdlib_ffi::sqlite::{SQL_KIND_SQL, SQL_KIND_TYPE_MISMATCH, sal_std_sqlite_last_error_kind, sal_std_sqlite_open_count};

const TEXT: &str = "héllo, 世界 🦀 \u{0} end";
const BLOB: [u8; 6] = [0x00, 0xFF, 0x00, 0x7F, 0x80, 0x00];
const FLOATS: [f64; 6] = [0.1, -2.5e-310, f64::MAX, f64::MIN_POSITIVE, -0.0, f64::INFINITY];

/// A float cell.
fn sq_float(res: i64, row: i64, col: i64) -> (i32, f64) {
    let mut out = 0.0;
    let status = sal_std_sqlite_cell_float(res, row, col, Some(&mut out));
    (status, out)
}

/// A one-row result of `SELECT ?1, ?2, ...` over a list built by `fill`.
fn sq_select_params(conn: i64, sql: &str, fill: impl FnOnce(i64)) -> i64 {
    let p = sal_std_sqlite_params_new();
    assert!(p > 0);
    fill(p);
    let (status, res) = sq_call(|o| sal_std_sqlite_query(conn, sq_text(sql), p, o));
    assert_eq!(status, ERR_OK, "{sql}: {}", sq_last_error(conn));
    assert_eq!(sal_std_sqlite_params_free(p), ERR_OK);
    res
}

#[test]
fn all_value_kinds_round_trip_exactly() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    sq_exec_ok(conn, "CREATE TABLE v (id INTEGER PRIMARY KEY, n, i, f, t, b)");
    let insert = |i: i64, f: f64| {
        let p = sal_std_sqlite_params_new();
        let pushes = [
            sal_std_sqlite_params_push_null(p),
            sal_std_sqlite_params_push_int(p, i),
            sal_std_sqlite_params_push_float(p, f),
            sal_std_sqlite_params_push_text(p, sq_text(TEXT)),
            sal_std_sqlite_params_push_blob(p, make_sal_bytes(&BLOB).expect("bytes")),
        ];
        assert_eq!(pushes, [ERR_OK; 5]);
        let sql = sq_text("INSERT INTO v (n, i, f, t, b) VALUES (?1, ?2, ?3, ?4, ?5)");
        assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, sql, p, o)), (ERR_OK, 1));
        assert_eq!(sal_std_sqlite_params_free(p), ERR_OK);
    };
    let ints = [i64::MIN, i64::MAX, 0, -1, 1, 1 << 53];
    for (i, f) in ints.iter().zip(FLOATS) {
        insert(*i, f);
    }
    let (status, res) = sq_call(|o| sal_std_sqlite_query(conn, sq_text("SELECT n, i, f, t, b FROM v ORDER BY id"), 0, o));
    assert_eq!(status, ERR_OK);
    assert_eq!(sq_call(|o| sal_std_sqlite_row_count(res, o)), (ERR_OK, 6));
    assert_eq!(sq_call(|o| sal_std_sqlite_col_count(res, o)), (ERR_OK, 5));
    for (c, want) in ["n", "i", "f", "t", "b"].iter().enumerate() {
        let (status, h) = sq_call(|o| sal_std_sqlite_col_name(res, i64::try_from(c).expect("col"), o));
        assert_eq!((status, read_sal_str(h).as_deref()), (ERR_OK, Some(*want)));
    }
    for (row, (i, f)) in (0_i64..).zip(ints.iter().zip(FLOATS)) {
        let kinds: Vec<i64> = (0..5).map(|c| sq_call(|o| sal_std_sqlite_cell_kind(res, row, c, o)).1).collect();
        assert_eq!(kinds, [0, 1, 2, 3, 4], "row {row}");
        assert_eq!(sq_call(|o| sal_std_sqlite_cell_int(res, row, 1, o)), (ERR_OK, *i));
        let (status, got) = sq_float(res, row, 2);
        assert_eq!((status, got.to_bits()), (ERR_OK, f.to_bits()), "float {f:e} is bit-exact");
        let (status, t) = sq_call(|o| sal_std_sqlite_cell_text(res, row, 3, o));
        assert_eq!((status, read_sal_str(t).as_deref()), (ERR_OK, Some(TEXT)));
        let (status, b) = sq_call(|o| sal_std_sqlite_cell_blob(res, row, 4, o));
        assert_eq!((status, read_sal_bytes(b)), (ERR_OK, Some(BLOB.to_vec())));
    }
    assert_eq!(sal_std_sqlite_result_free(res), ERR_OK);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base, "zero leaked handles");
}

#[test]
fn typed_accessors_refuse_the_wrong_kind() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    let res = sq_select_params(conn, "SELECT ?1, ?2, ?3, ?4, ?5, CAST(x'C328' AS TEXT), ''", |p| {
        assert_eq!(sal_std_sqlite_params_push_null(p), ERR_OK);
        assert_eq!(sal_std_sqlite_params_push_int(p, 5), ERR_OK);
        assert_eq!(sal_std_sqlite_params_push_float(p, 1.5), ERR_OK);
        assert_eq!(sal_std_sqlite_params_push_text(p, sq_text("5")), ERR_OK);
        assert_eq!(sal_std_sqlite_params_push_blob(p, make_sal_bytes(&[]).expect("bytes")), ERR_OK);
    });
    assert_eq!(sq_call(|o| sal_std_sqlite_cell_kind(res, 0, 5, o)), (ERR_OK, 4), "non-UTF-8 text is a lossless blob");
    let (_, raw) = sq_call(|o| sal_std_sqlite_cell_blob(res, 0, 5, o));
    assert_eq!(read_sal_bytes(raw), Some(vec![0xC3, 0x28]));
    let (_, empty) = sq_call(|o| sal_std_sqlite_cell_text(res, 0, 6, o));
    assert_eq!(read_sal_str(empty).as_deref(), Some(""), "empty text");
    let (_, empty) = sq_call(|o| sal_std_sqlite_cell_blob(res, 0, 4, o));
    assert_eq!(read_sal_bytes(empty), Some(Vec::new()), "empty blob");
    let wrong: [(i64, &str); 4] = [(0, "null"), (2, "float"), (3, "text"), (4, "blob")];
    for (col, what) in wrong {
        assert_eq!(sq_call(|o| sal_std_sqlite_cell_int(res, 0, col, o)).0, ERR_SQL, "{what} as int");
        assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_TYPE_MISMATCH);
    }
    assert_eq!(sq_float(res, 0, 1).0, ERR_SQL, "int as float (no silent conversion)");
    assert_eq!(sq_call(|o| sal_std_sqlite_cell_text(res, 0, 1, o)).0, ERR_SQL, "int as text");
    assert_eq!(sq_call(|o| sal_std_sqlite_cell_blob(res, 0, 3, o)).0, ERR_SQL, "text as blob");
    for (row, col) in [(1, 0), (0, 7), (-1, 0), (0, -1), (i64::MAX, i64::MAX)] {
        assert_eq!(sq_call(|o| sal_std_sqlite_cell_kind(res, row, col, o)).0, ERR_NOT_FOUND, "({row}, {col})");
    }
    assert_eq!(sq_call(|o| sal_std_sqlite_col_name(res, 7, o)).0, ERR_NOT_FOUND);
    assert_eq!(sal_std_sqlite_cell_int(res, 0, 1, None), ERR_INVALID_ARG, "null out-param");
    assert_eq!(sal_std_sqlite_result_free(res), ERR_OK);
    assert_eq!(sal_std_sqlite_result_free(res), ERR_INVALID_HANDLE, "double free");
    assert_eq!(sq_call(|o| sal_std_sqlite_row_count(res, o)).0, ERR_INVALID_HANDLE, "stale result");
    assert_eq!(sq_call(|o| sal_std_sqlite_cell_kind(res, 0, 0, o)).0, ERR_INVALID_HANDLE);
    let none = sq_select_params(conn, "SELECT 1 AS a, 2 AS b WHERE 0", |_| {});
    assert_eq!(sq_call(|o| sal_std_sqlite_row_count(none, o)), (ERR_OK, 0));
    assert_eq!(sq_call(|o| sal_std_sqlite_col_count(none, o)), (ERR_OK, 2), "columns are known without rows");
    assert_eq!(sal_std_sqlite_result_free(none), ERR_OK);
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base);
}

#[test]
fn bad_parameters_and_statements_fail_cleanly() {
    let _guard = sq_serial();
    let base = sal_std_sqlite_open_count();
    let conn = sq_memory();
    sq_exec_ok(conn, "CREATE TABLE t (x INTEGER)");
    let p = sal_std_sqlite_params_new();
    assert_eq!(sal_std_sqlite_params_push_float(p, f64::NAN), ERR_INVALID_ARG, "NaN would be stored as NULL");
    assert_eq!(sal_std_sqlite_params_push_text(p, 0), ERR_INVALID_ARG, "not a string handle");
    assert_eq!(sal_std_sqlite_params_push_blob(p, 0), ERR_INVALID_ARG, "not a bytes handle");
    assert_eq!(sal_std_sqlite_params_push_int(p, 1), ERR_OK);
    let too_many = sq_text("INSERT INTO t VALUES (1)");
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, too_many, p, o)).0, ERR_INVALID_ARG, "parameter count mismatch");
    let too_few = sq_text("INSERT INTO t VALUES (?1 + ?2)");
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, too_few, p, o)).0, ERR_INVALID_ARG);
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, sq_text("INSERT INTO t VALUES (?)"), p, o)), (ERR_OK, 1));
    assert_eq!(sal_std_sqlite_params_free(p), ERR_OK);
    assert_eq!(sal_std_sqlite_params_free(p), ERR_INVALID_HANDLE, "double free");
    assert_eq!(sal_std_sqlite_params_push_int(p, 1), ERR_INVALID_HANDLE, "stale list");
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, sq_text("SELECT 1"), p, o)).0, ERR_INVALID_HANDLE, "stale list in exec");
    assert_eq!(sq_exec(conn, "SELEC 1").0, ERR_SQL, "syntax error");
    assert_eq!(sal_std_sqlite_last_error_kind(), SQL_KIND_SQL);
    assert!(sq_last_error(conn).contains("syntax error"), "{}", sq_last_error(conn));
    assert_eq!(sq_exec(conn, "INSERT INTO missing VALUES (1)").0, ERR_SQL);
    assert!(sq_last_error(conn).contains("no such table"), "{}", sq_last_error(conn));
    assert_eq!(sq_exec(conn, "SELECT x FROM t").0, ERR_SQL, "exec of a row-returning statement");
    assert_eq!(sq_exec(conn, "   ").0, ERR_INVALID_ARG, "empty statement");
    assert_eq!(sq_call(|o| sal_std_sqlite_exec(conn, 0, 0, o)).0, ERR_INVALID_ARG, "not a string handle");
    assert_eq!(sal_std_sqlite_exec(conn, sq_text("SELECT 1"), 0, None), ERR_INVALID_ARG, "null out-param");
    assert_eq!(sal_std_sqlite_query(conn, sq_text("SELECT 1"), 0, None), ERR_INVALID_ARG);
    assert_eq!(sq_call(|o| sal_std_sqlite_query(999_999, sq_text("SELECT 1"), 0, o)).0, ERR_INVALID_HANDLE);
    assert_eq!(sq_exec_ok(conn, "INSERT INTO t VALUES (2)"), 1, "the connection is still healthy");
    assert_eq!(sal_std_sqlite_close(conn), ERR_OK);
    assert_eq!(sal_std_sqlite_open_count(), base, "zero leaked handles");
}

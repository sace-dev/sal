//! Materialized `stdlib::sqlite` result sets.

use super::{SQL_KIND_TYPE_MISMATCH, SqlFail};
use crate::ffi_helpers::{put_bytes, put_str};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_NOT_FOUND, ERR_OK, ERR_SQL, HandleTable};
use rusqlite::types::ValueRef;

/// One cell of a result set.
#[derive(Clone)]
pub(crate) enum SqlCell {
    Null,
    Int(i64),
    Float(f64),
    Text(String),
    Blob(Vec<u8>),
}

impl SqlCell {
    /// Copies an engine value (non-UTF-8 text becomes a blob).
    pub(crate) fn of(v: ValueRef<'_>) -> Self {
        match v {
            ValueRef::Null => Self::Null,
            ValueRef::Integer(i) => Self::Int(i),
            ValueRef::Real(f) => Self::Float(f),
            ValueRef::Text(t) => std::str::from_utf8(t).map_or_else(|_| Self::Blob(t.to_vec()), |s| Self::Text(s.to_owned())),
            ValueRef::Blob(b) => Self::Blob(b.to_vec()),
        }
    }

    /// The stable kind code (`0` NULL .. `4` blob).
    fn kind(&self) -> i64 {
        match self {
            Self::Null => 0,
            Self::Int(_) => 1,
            Self::Float(_) => 2,
            Self::Text(_) => 3,
            Self::Blob(_) => 4,
        }
    }

    /// Approximate bytes this cell keeps alive (for the result-size cap).
    pub(crate) fn cost(&self) -> usize {
        16 + match self {
            Self::Text(t) => t.len(),
            Self::Blob(b) => b.len(),
            Self::Null | Self::Int(_) | Self::Float(_) => 0,
        }
    }
}

/// A fully materialized result set.
pub(crate) struct QueryResult {
    pub(crate) columns: Vec<String>,
    pub(crate) rows: Vec<Vec<SqlCell>>,
}

/// Every live result set.
pub(crate) static RESULTS: HandleTable<QueryResult> = HandleTable::new();

/// Runs `f` on result set `res`, writing its count to `out`.
fn sql_count(res: i64, out: Option<&mut i64>, f: impl FnOnce(&QueryResult) -> usize) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(n) = RESULTS.with(res, f) else { return ERR_INVALID_HANDLE };
    *slot = i64::try_from(n).unwrap_or(i64::MAX);
    ERR_OK
}

/// A copy of cell (`row`, `col`) of result set `res`.
fn sql_cell(res: i64, row: i64, col: i64) -> Result<SqlCell, i32> {
    let found = RESULTS.with(res, |q| {
        let r = usize::try_from(row).ok()?;
        let c = usize::try_from(col).ok()?;
        q.rows.get(r)?.get(c).cloned()
    });
    found.ok_or(ERR_INVALID_HANDLE)?.ok_or(ERR_NOT_FOUND)
}

/// A cell read with the wrong typed accessor.
fn sql_mismatch(want: &str) -> i32 {
    SqlFail::new(ERR_SQL, SQL_KIND_TYPE_MISMATCH, want).status()
}

// @sace-calls sql_count
/// The number of rows.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_row_count(res: i64, out: Option<&mut i64>) -> i32 {
    sql_count(res, out, |q| q.rows.len())
}

// @sace-calls sql_count
/// The number of columns.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_col_count(res: i64, out: Option<&mut i64>) -> i32 {
    sql_count(res, out, |q| q.columns.len())
}

// @sace-calls put_str
/// The name of column `col` as a fresh SAL `String`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_col_name(res: i64, col: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let found = RESULTS.with(res, |q| usize::try_from(col).ok().and_then(|c| q.columns.get(c).cloned()));
    match found {
        None => ERR_INVALID_HANDLE,
        Some(None) => ERR_NOT_FOUND,
        Some(Some(name)) => put_str(slot, &name),
    }
}

// @sace-calls sql_cell
// @sace-calls kind
/// The kind code of a cell.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_cell_kind(res: i64, row: i64, col: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match sql_cell(res, row, col) {
        Ok(cell) => {
            *slot = cell.kind();
            ERR_OK
        }
        Err(code) => code,
    }
}

// @sace-calls sql_cell
// @sace-calls sql_mismatch
/// An integer cell; any other kind is `ERR_SQL` (`SQL_KIND_TYPE_MISMATCH`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_cell_int(res: i64, row: i64, col: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match sql_cell(res, row, col) {
        Ok(SqlCell::Int(v)) => {
            *slot = v;
            ERR_OK
        }
        Ok(_) => sql_mismatch("cell is not an integer"),
        Err(code) => code,
    }
}

// @sace-calls sql_cell
// @sace-calls sql_mismatch
/// A float cell; any other kind is `ERR_SQL` (`SQL_KIND_TYPE_MISMATCH`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_cell_float(res: i64, row: i64, col: i64, out: Option<&mut f64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match sql_cell(res, row, col) {
        Ok(SqlCell::Float(v)) => {
            *slot = v;
            ERR_OK
        }
        Ok(_) => sql_mismatch("cell is not a float"),
        Err(code) => code,
    }
}

// @sace-calls sql_cell
// @sace-calls sql_mismatch
// @sace-calls put_str
/// A UTF-8 text cell as a fresh SAL `String`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_cell_text(res: i64, row: i64, col: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match sql_cell(res, row, col) {
        Ok(SqlCell::Text(text)) => put_str(slot, &text),
        Ok(_) => sql_mismatch("cell is not text"),
        Err(code) => code,
    }
}

// @sace-calls sql_cell
// @sace-calls sql_mismatch
// @sace-calls put_bytes
/// A blob cell as a fresh SAL `Bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_cell_blob(res: i64, row: i64, col: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match sql_cell(res, row, col) {
        Ok(SqlCell::Blob(data)) => put_bytes(slot, &data),
        Ok(_) => sql_mismatch("cell is not a blob"),
        Err(code) => code,
    }
}

/// Frees result set `res`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_result_free(res: i64) -> i32 {
    RESULTS.remove_status(res)
}

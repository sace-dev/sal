//! Hosted `stdlib::sqlite` FFI exports (SAL 1.1.5 Wave 3C): bundled `SQLite` through `rusqlite`.

pub mod conn;
pub mod exec;
pub mod params;
pub mod result;
pub mod tx;

use crate::JitSymbol;
use crate::handles::{ERR_INVALID_ARG, ERR_IO, ERR_NOT_FOUND, ERR_SQL};
use rusqlite::ffi::ErrorCode;
use std::cell::Cell;

/// No error recorded on this thread yet.
pub const SQL_KIND_NONE: i64 = 0;

/// Any other engine error (syntax, missing table, read-only database, ...).
pub const SQL_KIND_SQL: i64 = 1;

/// The database stayed locked past the busy timeout.
pub const SQL_KIND_BUSY: i64 = 2;

/// A `UNIQUE`, `NOT NULL`, `CHECK` or `FOREIGN KEY` constraint failed.
pub const SQL_KIND_CONSTRAINT: i64 = 3;

/// A cell was read as the wrong type, or the engine reported a datatype mismatch.
pub const SQL_KIND_TYPE_MISMATCH: i64 = 4;

/// A transaction rule was broken.
pub const SQL_KIND_TX_ACTIVE: i64 = 5;

thread_local! {
    /// The `SQL_KIND_*` of the last failed `sal_std_sqlite_*` call on this thread.
    static LAST_KIND: Cell<i64> = const { Cell::new(SQL_KIND_NONE) };
}

/// A failed operation: the C status, its `SQL_KIND_*` and a diagnostic message.
pub(crate) struct SqlFail {
    pub(crate) status: i32,
    pub(crate) kind: i64,
    pub(crate) message: String,
}

impl SqlFail {
    /// A failure with an explicit status and kind.
    pub(crate) fn new(status: i32, kind: i64, message: &str) -> Self {
        Self { status, kind, message: message.to_owned() }
    }

    /// A broken transaction rule (`ERR_SQL`, [`SQL_KIND_TX_ACTIVE`]).
    pub(crate) fn tx_rule(message: &str) -> Self {
        Self::new(ERR_SQL, SQL_KIND_TX_ACTIVE, message)
    }

    // @sace-calls new
    /// A malformed argument (`ERR_INVALID_ARG`).
    pub(crate) fn bad_arg(message: &str) -> Self {
        Self::new(ERR_INVALID_ARG, SQL_KIND_SQL, message)
    }

    /// Records the kind for [`sal_std_sqlite_last_error_kind`] and returns the status.
    pub(crate) fn status(&self) -> i32 {
        LAST_KIND.with(|k| k.set(self.kind));
        self.status
    }
}

// @sace-calls new
/// The status and kind of a `rusqlite` error.
pub(crate) fn sql_fail_of(err: &rusqlite::Error) -> SqlFail {
    use rusqlite::Error as E;
    let (status, kind) = match err {
        E::InvalidParameterCount(..) | E::MultipleStatement | E::Empty | E::NulError(_) | E::InvalidPath(_) => {
            (ERR_INVALID_ARG, SQL_KIND_SQL)
        }
        _ => match err.sqlite_error_code() {
            Some(ErrorCode::ConstraintViolation) => (ERR_SQL, SQL_KIND_CONSTRAINT),
            Some(ErrorCode::DatabaseBusy | ErrorCode::DatabaseLocked) => (ERR_SQL, SQL_KIND_BUSY),
            Some(ErrorCode::TypeMismatch) => (ERR_SQL, SQL_KIND_TYPE_MISMATCH),
            Some(ErrorCode::CannotOpen) => (ERR_NOT_FOUND, SQL_KIND_SQL),
            Some(ErrorCode::SystemIoFailure | ErrorCode::DiskFull) => (ERR_IO, SQL_KIND_SQL),
            _ => (ERR_SQL, SQL_KIND_SQL),
        },
    };
    SqlFail { status, kind, message: err.to_string() }
}

/// The `SQL_KIND_*` of the last failed `sal_std_sqlite_*` call on the calling thread
/// ([`SQL_KIND_NONE`] if none failed yet). Read it right after an `ERR_SQL` status.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_last_error_kind() -> i64 {
    LAST_KIND.with(Cell::get)
}

/// Live connections + transactions + parameter lists + result sets (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_open_count() -> i64 {
    [conn::CONNS.live_count(), tx::TXS.live_count(), params::PARAMS.live_count(), result::RESULTS.live_count()]
        .into_iter()
        .fold(0_i64, i64::saturating_add)
}

/// Every `stdlib::sqlite` export, as registered with the `sal` JIT.
const SQLITE_SYMBOLS: &[JitSymbol] = jit_symbols![
    conn::sal_std_sqlite_open,
    conn::sal_std_sqlite_close,
    conn::sal_std_sqlite_last_insert_rowid,
    conn::sal_std_sqlite_last_error,
    sal_std_sqlite_last_error_kind,
    tx::sal_std_sqlite_tx_begin,
    tx::sal_std_sqlite_tx_commit,
    tx::sal_std_sqlite_tx_rollback,
    params::sal_std_sqlite_params_new,
    params::sal_std_sqlite_params_push_null,
    params::sal_std_sqlite_params_push_int,
    params::sal_std_sqlite_params_push_float,
    params::sal_std_sqlite_params_push_text,
    params::sal_std_sqlite_params_push_blob,
    params::sal_std_sqlite_params_free,
    exec::sal_std_sqlite_exec,
    exec::sal_std_sqlite_tx_exec,
    exec::sal_std_sqlite_query,
    exec::sal_std_sqlite_tx_query,
    result::sal_std_sqlite_row_count,
    result::sal_std_sqlite_col_count,
    result::sal_std_sqlite_col_name,
    result::sal_std_sqlite_cell_kind,
    result::sal_std_sqlite_cell_int,
    result::sal_std_sqlite_cell_float,
    result::sal_std_sqlite_cell_text,
    result::sal_std_sqlite_cell_blob,
    result::sal_std_sqlite_result_free,
    sal_std_sqlite_open_count,
];

/// `sal_std_sqlite_*` JIT exports.
#[must_use]
pub(crate) fn sqlite_jit_symbols() -> &'static [JitSymbol] {
    SQLITE_SYMBOLS
}

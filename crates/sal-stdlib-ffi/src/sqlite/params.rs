//! Typed `stdlib::sqlite` parameter lists: SAL `SqlValue`s pushed one by one, then bound
//! positionally (`?1`, `?2`, ... or bare `?`) by `exec` / `query`.

use crate::handles::{ERR_INVALID_ARG, ListTable};
use crate::rt_bridge::{read_sal_bytes, read_sal_str};
use rusqlite::types::Value;

/// Most values one list may hold (`SQLite`'s default `SQLITE_MAX_VARIABLE_NUMBER`).
pub const SQL_MAX_PARAMS: usize = 32_766;

/// Every live parameter list.
pub(crate) static PARAMS: ListTable<Value> = ListTable::new(SQL_MAX_PARAMS);

/// The values of list `params` (`0`: no parameters); `Err(ERR_INVALID_HANDLE)` for unknown.
pub(crate) fn sql_params_of(params: i64) -> Result<Vec<Value>, i32> {
    PARAMS.snapshot(params)
}

/// A new, empty parameter list (`0` only once every handle has been handed out).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_new() -> i64 {
    PARAMS.create()
}

/// Appends SQL `NULL`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_push_null(h: i64) -> i32 {
    PARAMS.push(h, Value::Null)
}

/// Appends a 64-bit integer.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_push_int(h: i64, v: i64) -> i32 {
    PARAMS.push(h, Value::Integer(v))
}

/// Appends a float. `NaN` is `ERR_INVALID_ARG`: `SQLite` would silently store it as `NULL`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_push_float(h: i64, v: f64) -> i32 {
    if v.is_nan() {
        return ERR_INVALID_ARG;
    }
    PARAMS.push(h, Value::Real(v))
}

/// Appends a copy of the SAL `String` `s` as `TEXT`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_push_text(h: i64, s: i64) -> i32 {
    let Some(text) = read_sal_str(s) else { return ERR_INVALID_ARG };
    PARAMS.push(h, Value::Text(text))
}

/// Appends a copy of the SAL `Bytes` `b` as a `BLOB`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_push_blob(h: i64, b: i64) -> i32 {
    let Some(data) = read_sal_bytes(b) else { return ERR_INVALID_ARG };
    PARAMS.push(h, Value::Blob(data))
}

/// Frees parameter list `h`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_sqlite_params_free(h: i64) -> i32 {
    PARAMS.free(h)
}

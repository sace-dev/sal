//! Header lists built by SAL and parsed HTTP messages read back by SAL.

use super::conn::TlsInfo;
use super::url::{valid_header_name, valid_header_value};
use super::wire::HeaderList;
use crate::ffi_helpers::{put_bytes, put_str};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_OK, HandleTable, ListTable};
use crate::rt_bridge::read_sal_str;

/// Most fields in one header list.
pub const MAX_LIST_HEADERS: usize = 256;

/// A received response (`status`, empty `method` / `path`) or request (`status` 0).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct HttpMessage {
    /// Response status code (0 for requests).
    pub status: i64,
    /// Request method (empty for responses).
    pub method: String,
    /// Request target (empty for responses).
    pub path: String,
    /// Header fields in wire order.
    pub headers: HeaderList,
    /// The decoded body.
    pub body: Vec<u8>,
    /// What the connection negotiated.
    pub tls: TlsInfo,
}

/// Live parsed messages.
pub static MESSAGES: HandleTable<HttpMessage> = HandleTable::new();

/// Live header lists.
pub static HEADER_LISTS: ListTable<(String, String)> = ListTable::new(MAX_LIST_HEADERS);

/// A copy of header list `handle`; `0` is the empty list.
///
/// # Errors
/// `ERR_INVALID_HANDLE` for a non-zero handle that is not live.
pub fn header_list(handle: i64) -> Result<HeaderList, i32> {
    HEADER_LISTS.snapshot(handle)
}

/// A new, empty header list (`0` once every handle is used up).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_headers_new() -> i64 {
    HEADER_LISTS.create()
}

// @sace-calls valid_header_name
// @sace-calls valid_header_value
/// Appends `name: value`; `ERR_INVALID_ARG` for an invalid name or value, `ERR_LIMIT` past
/// [`MAX_LIST_HEADERS`] fields.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_headers_push(list: i64, name: i64, value: i64) -> i32 {
    let (Some(name), Some(value)) = (read_sal_str(name), read_sal_str(value)) else { return ERR_INVALID_ARG };
    if !valid_header_name(&name) || !valid_header_value(&value) {
        return ERR_INVALID_ARG;
    }
    HEADER_LISTS.push(list, (name, value))
}

/// Frees a header list.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_headers_free(list: i64) -> i32 {
    HEADER_LISTS.free(list)
}

/// Writes `f(message)` (an integer) to `out`.
fn msg_int(msg: i64, out: Option<&mut i64>, f: impl FnOnce(&HttpMessage) -> i64) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match MESSAGES.with(msg, f) {
        Some(v) => {
            *slot = v;
            ERR_OK
        }
        None => ERR_INVALID_HANDLE,
    }
}

// @sace-calls put_str
/// Writes a fresh SAL `String` holding `f(message)` to `out` (`ERR_INVALID_ARG` when `f`
/// returns `None`, an index out of range).
fn msg_text(msg: i64, out: Option<&mut i64>, f: impl FnOnce(&HttpMessage) -> Option<String>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(text) = MESSAGES.with(msg, f) else { return ERR_INVALID_HANDLE };
    text.map_or(ERR_INVALID_ARG, |t| put_str(slot, &t))
}

/// The header at `index` of a message.
fn msg_header(m: &HttpMessage, index: i64) -> Option<&(String, String)> {
    usize::try_from(index).ok().and_then(|i| m.headers.get(i))
}

// @sace-calls msg_int
/// Response status code (0 for a request).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_status(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_int(msg, out, |m| m.status)
}

// @sace-calls msg_text
/// Request method (empty for a response).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_method(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| Some(m.method.clone()))
}

// @sace-calls msg_text
/// Request target (empty for a response).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_path(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| Some(m.path.clone()))
}

// @sace-calls msg_int
/// Number of header fields.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_header_count(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_int(msg, out, |m| i64::try_from(m.headers.len()).unwrap_or(i64::MAX))
}

// @sace-calls msg_text
// @sace-calls msg_header
/// Name of header field `index`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_header_name(msg: i64, index: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| msg_header(m, index).map(|(n, _)| n.clone()))
}

// @sace-calls msg_text
// @sace-calls msg_header
/// Value of header field `index`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_header_value(msg: i64, index: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| msg_header(m, index).map(|(_, v)| v.clone()))
}

// @sace-calls put_bytes
/// The body as a fresh SAL `Bytes`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_body(msg: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(body) = MESSAGES.with(msg, |m| m.body.clone()) else { return ERR_INVALID_HANDLE };
    put_bytes(slot, &body)
}

// @sace-calls msg_int
// @sace-calls is_post_quantum
/// TLS flags: bit 0 = TLS, bit 1 = post-quantum key exchange (`X25519MLKEM768`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_tls_flags(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_int(msg, out, |m| i64::from(m.tls.is_tls) | (i64::from(m.tls.is_post_quantum()) << 1))
}

// @sace-calls msg_text
/// Negotiated key-exchange group (empty on plain HTTP).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_tls_group(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| Some(m.tls.group.clone()))
}

// @sace-calls msg_text
/// Negotiated cipher suite (empty on plain HTTP).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_tls_cipher(msg: i64, out: Option<&mut i64>) -> i32 {
    msg_text(msg, out, |m| Some(m.tls.cipher.clone()))
}

/// Frees a message.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_msg_close(msg: i64) -> i32 {
    MESSAGES.remove_status(msg)
}

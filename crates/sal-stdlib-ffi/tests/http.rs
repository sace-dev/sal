//! Wave 3B `stdlib::http` against real sockets: the post-quantum TLS 1.3 matrix
//! (`PostQuantumStrict` / `HybridPreferred` clients against PQ and classical-only servers),
//! the `libcrux` provider's primitives and every cipher suite in memory, and plain HTTP/1.1
//! framing, limits, timeouts, header-injection defenses and zero leaked handles.
//!
//! Strings and bytes live on the real `sal-native` runtime (`common::link_runtime`). Client and
//! server run on one thread exactly as single-threaded SAL code does: `request_start` sends from
//! a background thread while this thread accepts and responds, then `request_finish` joins.
//! Tests share process-wide handle tables, so they run one at a time under [`serial`].

use sal_stdlib_ffi::handles::ERR_OK;
use sal_stdlib_ffi::http::client::{sal_std_http_request, sal_std_http_request_finish, sal_std_http_request_start};
use sal_stdlib_ffi::http::message::{
    sal_std_http_headers_free, sal_std_http_headers_new, sal_std_http_headers_push, sal_std_http_msg_body,
    sal_std_http_msg_close, sal_std_http_msg_header_count, sal_std_http_msg_header_name, sal_std_http_msg_header_value,
    sal_std_http_msg_method, sal_std_http_msg_path, sal_std_http_msg_status, sal_std_http_msg_tls_cipher,
    sal_std_http_msg_tls_flags, sal_std_http_msg_tls_group,
};
use sal_stdlib_ffi::http::server::{
    sal_std_http_exchange_request, sal_std_http_open_count, sal_std_http_respond, sal_std_http_server_accept,
    sal_std_http_server_bind, sal_std_http_server_bind_tls, sal_std_http_server_close, sal_std_http_server_port,
};
use sal_stdlib_ffi::rt_bridge::{read_sal_bytes, read_sal_str};
use std::sync::{Mutex, MutexGuard, PoisonError};

mod common;

#[path = "http/crypto.rs"]
mod crypto;

#[path = "http/fixtures.rs"]
mod fixtures;

#[path = "http/plain.rs"]
mod plain;

#[path = "http/tls.rs"]
mod tls;

/// `PostQuantumStrict`.
const STRICT: i64 = 0;

/// `HybridPreferred`.
const HYBRID: i64 = 1;

/// Classical `X25519`-only server (interop testing).
const CLASSICAL: i64 = 2;

// @sace-calls link_runtime
/// Serializes the tests: handle counts are process-wide.
fn serial() -> MutexGuard<'static, ()> {
    static LOCK: Mutex<()> = Mutex::new(());
    common::link_runtime();
    LOCK.lock().unwrap_or_else(PoisonError::into_inner)
}

// @sace-calls sal_str
/// A SAL `String` handle on the real runtime.
fn text(s: &str) -> i64 {
    common::sal_str(s)
}

// @sace-calls sal_bytes
/// A SAL `Bytes` handle on the real runtime.
fn sal_bytes(data: &[u8]) -> i64 {
    common::sal_bytes(data)
}

// @sace-calls call_out
/// Runs an FFI call with an out-param: `(status, value)`.
fn call(f: impl FnOnce(Option<&mut i64>) -> i32) -> (i32, i64) {
    common::call_out(f)
}

// @sace-calls text
/// A header-list handle holding `pairs` (`0` for none).
fn header_list(pairs: &[(&str, &str)]) -> i64 {
    if pairs.is_empty() {
        return 0;
    }
    let list = sal_std_http_headers_new();
    for (name, value) in pairs {
        assert_eq!(sal_std_http_headers_push(list, text(name), text(value)), ERR_OK, "{name}: {value}");
    }
    list
}

/// A message read back through every getter (the handle is closed).
#[derive(Debug, Default)]
struct Message {
    status: i64,
    method: String,
    path: String,
    headers: Vec<(String, String)>,
    body: Vec<u8>,
    is_tls: bool,
    is_pq: bool,
    group: String,
    cipher: String,
}

impl Message {
    /// The first value of header `name` (case-insensitive).
    fn header(&self, name: &str) -> Option<&str> {
        self.headers.iter().find(|(n, _)| n.eq_ignore_ascii_case(name)).map(|(_, v)| v.as_str())
    }
}

fn get_text(f: impl FnOnce(Option<&mut i64>) -> i32) -> String {
    let (status, h) = call(f);
    assert_eq!(status, ERR_OK);
    read_sal_str(h).expect("string result")
}

// @sace-calls get_text
// @sace-calls call
/// Reads message `msg` through the getters and closes it.
fn read_message(msg: i64) -> Message {
    let (status, code) = call(|o| sal_std_http_msg_status(msg, o));
    assert_eq!(status, ERR_OK);
    let (status, count) = call(|o| sal_std_http_msg_header_count(msg, o));
    assert_eq!(status, ERR_OK);
    let headers = (0..count)
        .map(|i| (get_text(|o| sal_std_http_msg_header_name(msg, i, o)), get_text(|o| sal_std_http_msg_header_value(msg, i, o))))
        .collect();
    let (status, body) = call(|o| sal_std_http_msg_body(msg, o));
    assert_eq!(status, ERR_OK);
    let (status, flags) = call(|o| sal_std_http_msg_tls_flags(msg, o));
    assert_eq!(status, ERR_OK);
    let out = Message {
        status: code,
        method: get_text(|o| sal_std_http_msg_method(msg, o)),
        path: get_text(|o| sal_std_http_msg_path(msg, o)),
        headers,
        body: read_sal_bytes(body).expect("body bytes"),
        is_tls: flags & 1 != 0,
        is_pq: flags & 2 != 0,
        group: get_text(|o| sal_std_http_msg_tls_group(msg, o)),
        cipher: get_text(|o| sal_std_http_msg_tls_cipher(msg, o)),
    };
    assert_eq!(sal_std_http_msg_close(msg), ERR_OK);
    out
}

/// One client request.
struct Req<'a> {
    method: &'a str,
    url: String,
    headers: &'a [(&'a str, &'a str)],
    body: &'a [u8],
    policy: i64,
    timeout_ms: i64,
    max_body: i64,
    ca: &'a str,
}

impl Req<'_> {
    /// A `GET` of `url` (strict policy, 5 s, default cap, system roots).
    fn get(url: String) -> Self {
        Self { method: "GET", url, headers: &[], body: b"", policy: STRICT, timeout_ms: 5000, max_body: 0, ca: "" }
    }
}

// @sace-calls header_list
// @sace-calls text
// @sace-calls sal_bytes
/// Runs `f` with the request's SAL arguments and frees the header list.
fn with_args(r: &Req<'_>, f: impl FnOnce(i64, i64, i64, i64, i64) -> i32) -> i32 {
    let headers = header_list(r.headers);
    let status = f(text(r.method), text(&r.url), headers, sal_bytes(r.body), text(r.ca));
    if headers != 0 {
        assert_eq!(sal_std_http_headers_free(headers), ERR_OK);
    }
    status
}

// @sace-calls with_args
// @sace-calls read_message
/// A synchronous request: the response, or the error status.
fn request(r: &Req<'_>) -> Result<Message, i32> {
    let mut msg = 0;
    let status = with_args(r, |m, u, h, b, ca| sal_std_http_request(m, u, h, b, r.policy, r.timeout_ms, r.max_body, ca, Some(&mut msg)));
    if status == ERR_OK { Ok(read_message(msg)) } else { Err(status) }
}

// @sace-calls with_args
/// Starts a background request; the pending handle or the error status.
fn start(r: &Req<'_>) -> Result<i64, i32> {
    let mut pending = 0;
    let status =
        with_args(r, |m, u, h, b, ca| sal_std_http_request_start(m, u, h, b, r.policy, r.timeout_ms, r.max_body, ca, Some(&mut pending)));
    if status == ERR_OK { Ok(pending) } else { Err(status) }
}

/// Joins a background request.
fn finish(pending: i64) -> Result<Message, i32> {
    let (status, msg) = call(|o| sal_std_http_request_finish(pending, o));
    if status == ERR_OK { Ok(read_message(msg)) } else { Err(status) }
}

// @sace-calls call
// @sace-calls port_of
/// A plain listener on `127.0.0.1:0`: `(handle, port)`.
fn bind_plain() -> (i64, u16) {
    let (status, srv) = call(|o| sal_std_http_server_bind(text("127.0.0.1:0"), o));
    assert_eq!(status, ERR_OK);
    (srv, port_of(srv))
}

// @sace-calls port_of
/// A TLS listener on `127.0.0.1:0`: `(handle, port)`.
fn bind_tls(cert: &str, key: &str, policy: i64) -> (i64, u16) {
    let (status, srv) = call(|o| sal_std_http_server_bind_tls(text("127.0.0.1:0"), text(cert), text(key), policy, o));
    assert_eq!(status, ERR_OK);
    (srv, port_of(srv))
}

fn port_of(srv: i64) -> u16 {
    let (status, port) = call(|o| sal_std_http_server_port(srv, o));
    assert_eq!(status, ERR_OK);
    u16::try_from(port).expect("port")
}

/// Accepts one exchange: `(exchange handle, request)`, or the error status.
fn accept(srv: i64, timeout_ms: i64) -> Result<(i64, Message), i32> {
    let (status, ex) = call(|o| sal_std_http_server_accept(srv, timeout_ms, o));
    if status != ERR_OK {
        return Err(status);
    }
    let (status, msg) = call(|o| sal_std_http_exchange_request(ex, o));
    assert_eq!(status, ERR_OK);
    Ok((ex, read_message(msg)))
}

/// Responds on an exchange.
fn respond(ex: i64, status: i64, headers: &[(&str, &str)], body: &[u8]) -> i32 {
    let list = header_list(headers);
    let code = sal_std_http_respond(ex, status, list, sal_bytes(body));
    if list != 0 {
        assert_eq!(sal_std_http_headers_free(list), ERR_OK);
    }
    code
}

/// Closes a listener.
fn close_server(srv: i64) {
    assert_eq!(sal_std_http_server_close(srv), ERR_OK);
}

/// Live `stdlib::http` handles.
fn open_count() -> i64 {
    sal_std_http_open_count()
}

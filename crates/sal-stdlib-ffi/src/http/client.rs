//! The HTTP/1.1 client: one `Connection: close` request per call, over plain TCP or
//! post-quantum-first TLS 1.3.

use crate::handles;
use super::conn::{Conn, conn_connect, tls_client};
use super::message::{HttpMessage, MESSAGES, header_list};
use super::tls_provider::{TlsPolicy, tls_client_config};
use super::url::{HttpUrl, parse_url, reserved_header, valid_header_name, valid_header_value, valid_method};
use super::wire::{HeaderList, Inbound, parse_response_head, read_body, response_framing, wire_io_status, wire_request};
use crate::ffi_helpers::deadline_after;
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_IO, HandleTable};
use crate::rt_bridge::{read_sal_bytes, read_sal_str};
use std::io::Write;
use std::thread::{self, JoinHandle};

/// Default response body cap (16 MiB).
pub const DEFAULT_MAX_BODY: i64 = 16 * 1024 * 1024;

/// Largest accepted response body cap (1 GiB).
pub const MAX_BODY_LIMIT: i64 = 1024 * 1024 * 1024;

/// Most interim (`1xx`) responses skipped before the final one.
const MAX_INTERIM: usize = 8;

/// A request, fully copied out of the SAL runtime.
#[derive(Clone, Debug)]
pub struct ClientRequest {
    /// `GET`, `POST`, `PUT`, `DELETE`, `PATCH` or `HEAD`.
    pub method: String,
    /// Absolute `http` / `https` URL.
    pub url: String,
    /// Extra header fields (no `Host`, `Content-Length`, `Transfer-Encoding`, `Connection`).
    pub headers: HeaderList,
    /// Request body.
    pub body: Vec<u8>,
    /// TLS key-exchange policy (`ClassicalOnly` is refused).
    pub policy: TlsPolicy,
    /// Whole-request deadline in milliseconds (`<= 0`: none).
    pub timeout_ms: i64,
    /// Response body cap in bytes (`<= 0`: [`DEFAULT_MAX_BODY`]).
    pub max_body_bytes: i64,
    /// Trusted CA PEM bundle (empty: the system roots).
    pub custom_ca_pem: String,
}

/// The effective body cap for `max_body_bytes`.
fn client_body_cap(max_body_bytes: i64) -> usize {
    let cap = if max_body_bytes <= 0 { DEFAULT_MAX_BODY } else { max_body_bytes.min(MAX_BODY_LIMIT) };
    usize::try_from(cap).unwrap_or(usize::MAX)
}

// @sace-calls valid_method
// @sace-calls reserved_header
// @sace-calls valid_header_name
// @sace-calls valid_header_value
// @sace-calls parse_url
/// Checks everything that needs no network; the parsed URL.
fn client_validate(req: &ClientRequest) -> Result<HttpUrl, i32> {
    let bad_header = req.headers.iter().any(|(n, v)| reserved_header(n) || !valid_header_name(n) || !valid_header_value(v));
    if !valid_method(&req.method) || bad_header || req.policy == TlsPolicy::ClassicalOnly {
        return Err(ERR_INVALID_ARG);
    }
    parse_url(&req.url)
}

// @sace-calls new
// @sace-calls read_head
// @sace-calls parse_response_head
// @sace-calls response_framing
// @sace-calls read_body
/// Reads the final response, skipping up to [`MAX_INTERIM`] `1xx` responses.
fn client_read_response(conn: &mut Conn, head_request: bool, cap: usize) -> Result<(u16, HeaderList, Vec<u8>), i32> {
    let mut rd = Inbound::new(conn);
    for _ in 0..=MAX_INTERIM {
        let head = rd.read_head()?.ok_or(handles::ERR_HTTP_PROTOCOL)?;
        let (status, headers) = parse_response_head(&head)?;
        if (100..200).contains(&status) && status != 101 {
            continue;
        }
        let framing = response_framing(head_request, status, &headers)?;
        let body = read_body(&mut rd, framing, cap)?;
        return Ok((status, headers, body));
    }
    Err(handles::ERR_HTTP_PROTOCOL)
}

// @sace-calls client_validate
// @sace-calls client_body_cap
// @sace-calls deadline_after
// @sace-calls tls_client_config
// @sace-calls conn_connect
// @sace-calls tls_client
// @sace-calls plain
// @sace-calls wire_request
// @sace-calls wire_io_status
// @sace-calls tls_info
// @sace-calls client_read_response
// @sace-calls finish
/// Performs `req` on the calling thread.
///
/// # Errors
/// A [`crate::handles`] status code.
pub fn client_perform(req: &ClientRequest) -> Result<HttpMessage, i32> {
    let url = client_validate(req)?;
    let deadline = deadline_after(req.timeout_ms);
    let config = if url.tls { Some(tls_client_config(req.policy, &req.custom_ca_pem)?) } else { None };
    let sock = conn_connect(&url.host, url.port, deadline)?;
    let mut conn = match config {
        Some(config) => tls_client(sock, &url.host, config, req.policy, deadline)?,
        None => Conn::plain(sock, deadline),
    };
    let wire = wire_request(&req.method, &url, &req.headers, &req.body);
    conn.write_all(&wire).and_then(|()| conn.flush()).map_err(|e| wire_io_status(&e))?;
    let tls = conn.tls_info().clone();
    let (status, headers, body) = client_read_response(&mut conn, req.method == "HEAD", client_body_cap(req.max_body_bytes))?;
    conn.finish();
    Ok(HttpMessage { status: i64::from(status), headers, body, tls, ..HttpMessage::default() })
}

// @sace-calls header_list
// @sace-calls from_code
/// Copies a request out of SAL handles.
#[allow(clippy::too_many_arguments)]
fn client_gather(
    method: i64,
    url: i64,
    headers: i64,
    body: i64,
    policy: i64,
    timeout_ms: i64,
    max_body_bytes: i64,
    custom_ca_pem: i64,
) -> Result<ClientRequest, i32> {
    Ok(ClientRequest {
        method: read_sal_str(method).ok_or(ERR_INVALID_ARG)?,
        url: read_sal_str(url).ok_or(ERR_INVALID_ARG)?,
        headers: header_list(headers)?,
        body: read_sal_bytes(body).ok_or(ERR_INVALID_ARG)?,
        policy: TlsPolicy::from_code(policy, false).ok_or(ERR_INVALID_ARG)?,
        timeout_ms,
        max_body_bytes,
        custom_ca_pem: read_sal_str(custom_ca_pem).ok_or(ERR_INVALID_ARG)?,
    })
}

// @sace-calls client_gather
// @sace-calls client_perform
/// Performs one request and writes the response message handle to `out`.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn sal_std_http_request(
    method: i64,
    url: i64,
    headers: i64,
    body: i64,
    policy: i64,
    timeout_ms: i64,
    max_body_bytes: i64,
    custom_ca_pem: i64,
    out: Option<&mut i64>,
) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let outcome = client_gather(method, url, headers, body, policy, timeout_ms, max_body_bytes, custom_ca_pem).and_then(|r| client_perform(&r));
    match outcome {
        Ok(msg) => MESSAGES.insert_out(msg, slot),
        Err(code) => code,
    }
}

/// Requests running on background threads.
static PENDING: HandleTable<JoinHandle<Result<HttpMessage, i32>>> = HandleTable::new();

/// Live pending requests.
#[must_use]
pub fn pending_count() -> i64 {
    PENDING.live_count()
}

// @sace-calls client_gather
// @sace-calls client_validate
// @sace-calls client_perform
/// Validates arguments, starts the request on a background thread and writes a pending handle.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn sal_std_http_request_start(
    method: i64,
    url: i64,
    headers: i64,
    body: i64,
    policy: i64,
    timeout_ms: i64,
    max_body_bytes: i64,
    custom_ca_pem: i64,
    out: Option<&mut i64>,
) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let req = match client_gather(method, url, headers, body, policy, timeout_ms, max_body_bytes, custom_ca_pem) {
        Ok(req) => req,
        Err(code) => return code,
    };
    if let Err(code) = client_validate(&req) {
        return code;
    }
    let Ok(job) = thread::Builder::new().name("sal-http-request".into()).spawn(move || client_perform(&req)) else { return ERR_IO };
    PENDING.insert_out(job, slot)
}

/// Waits for a pending request and writes its response message handle to `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_request_finish(pending: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(job) = PENDING.remove(pending) else { return ERR_INVALID_HANDLE };
    match job.join() {
        Ok(Ok(msg)) => MESSAGES.insert_out(msg, slot),
        Ok(Err(code)) => code,
        Err(_) => ERR_IO,
    }
}

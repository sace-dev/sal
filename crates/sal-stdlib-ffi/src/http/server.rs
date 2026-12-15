//! The HTTP/1.1 server: listeners (plain or PQ-first TLS 1.3) and one-shot exchanges.

use crate::handles;
use super::client::pending_count;
use super::conn::{Conn, tls_server};
use super::message::{HEADER_LISTS, HttpMessage, MESSAGES, header_list};
use super::tls_provider::{TlsPolicy, tls_server_config};
use super::url::reserved_header;
use super::wire::{Inbound, parse_request_head, read_body, request_framing, wire_io_status, wire_response};
use crate::ffi_helpers::{deadline_after, io_status, poll_accept};
use crate::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_LIMIT, ERR_OK, HandleTable};
use crate::rt_bridge::{read_sal_bytes, read_sal_str};
use rustls::ServerConfig;
use std::io::{ErrorKind, Write};
use std::net::{TcpListener, TcpStream};
use std::sync::Arc;
use std::time::{Duration, Instant};

/// Largest accepted request body (16 MiB).
pub const SERVER_MAX_BODY: usize = 16 * 1024 * 1024;

/// Time allowed for an accepted connection's handshake and request, and again for writing
/// the response.
pub const SERVER_IO_TIMEOUT: Duration = Duration::from_secs(30);

/// A bound listener and its TLS setup (`None`: plain HTTP).
struct HttpListener {
    sock: TcpListener,
    tls: Option<(Arc<ServerConfig>, TlsPolicy)>,
}

/// An accepted connection and its request.
struct Exchange {
    conn: Conn,
    request: HttpMessage,
}

static SERVERS: HandleTable<Arc<HttpListener>> = HandleTable::new();
static EXCHANGES: HandleTable<Exchange> = HandleTable::new();

// @sace-calls io_status
/// Binds a non-blocking listener at `addr` and stores it.
fn server_listen(addr: i64, tls: Option<(Arc<ServerConfig>, TlsPolicy)>, slot: &mut i64) -> i32 {
    let Some(addr) = read_sal_str(addr).filter(|a| !a.is_empty()) else { return ERR_INVALID_ARG };
    let sock = match TcpListener::bind(addr.as_str()).and_then(|s| s.set_nonblocking(true).map(|()| s)) {
        Ok(sock) => sock,
        Err(err) if err.kind() == ErrorKind::InvalidInput => return ERR_INVALID_ARG,
        Err(err) => return io_status(&err),
    };
    SERVERS.insert_out(Arc::new(HttpListener { sock, tls }), slot)
}

// @sace-calls server_listen
/// Binds a plain HTTP listener at `addr` (`"127.0.0.1:0"` picks a free port).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_server_bind(addr: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    server_listen(addr, None, slot)
}

// @sace-calls from_code
// @sace-calls tls_server_config
// @sace-calls server_listen
/// Binds a TLS 1.3 listener serving the PEM chain `cert_pem` with the PEM key `key_pem`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_server_bind_tls(addr: i64, cert_pem: i64, key_pem: i64, policy: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let (Some(cert_pem), Some(key_pem)) = (read_sal_str(cert_pem), read_sal_str(key_pem)) else { return ERR_INVALID_ARG };
    let Some(policy) = TlsPolicy::from_code(policy, true) else { return ERR_INVALID_ARG };
    match tls_server_config(policy, &cert_pem, &key_pem) {
        Ok(config) => server_listen(addr, Some((config, policy)), slot),
        Err(code) => code,
    }
}

// @sace-calls io_status
/// The bound TCP port.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_server_port(srv: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(listener) = SERVERS.with(srv, Arc::clone) else { return ERR_INVALID_HANDLE };
    match listener.sock.local_addr() {
        Ok(addr) => {
            *slot = i64::from(addr.port());
            ERR_OK
        }
        Err(err) => io_status(&err),
    }
}

// @sace-calls new
// @sace-calls read_head
// @sace-calls parse_request_head
// @sace-calls request_framing
// @sace-calls read_body
/// Reads one request from `conn`.
fn server_read_request(conn: &mut Conn) -> Result<HttpMessage, i32> {
    let mut rd = Inbound::new(conn);
    let head = rd.read_head()?.ok_or(handles::ERR_HTTP_PROTOCOL)?;
    let (method, path, headers) = parse_request_head(&head)?;
    let framing = request_framing(&headers)?;
    let body = read_body(&mut rd, framing, SERVER_MAX_BODY)?;
    Ok(HttpMessage { method, path, headers, body, ..HttpMessage::default() })
}

// @sace-calls tls_server
// @sace-calls plain
// @sace-calls server_read_request
// @sace-calls tls_info
// @sace-calls wire_response
// @sace-calls finish
/// Handshakes (for TLS) and reads the request of an accepted connection.
fn server_open(listener: &HttpListener, sock: TcpStream) -> Result<Exchange, i32> {
    let deadline = Instant::now().checked_add(SERVER_IO_TIMEOUT);
    let mut conn = match &listener.tls {
        Some((config, policy)) => tls_server(sock, Arc::clone(config), *policy, deadline)?,
        None => Conn::plain(sock, deadline),
    };
    match server_read_request(&mut conn) {
        Ok(mut request) => {
            request.tls = conn.tls_info().clone();
            Ok(Exchange { conn, request })
        }
        Err(code) => {
            let status = match code {
                ERR_LIMIT => Some(413),
                handles::ERR_HTTP_PROTOCOL => Some(400),
                _ => None,
            };
            if let Some(status) = status {
                let _ = conn.write_all(&wire_response(status, &[], b"", true)).and_then(|()| conn.flush());
            }
            conn.finish();
            Err(code)
        }
    }
}

// @sace-calls poll_accept
// @sace-calls server_open
// @sace-calls deadline_after
/// Waits at most `timeout_ms` (`<= 0`: forever) for a connection, reads its request and
/// writes an exchange handle to `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_server_accept(srv: i64, timeout_ms: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    let Some(listener) = SERVERS.with(srv, Arc::clone) else { return ERR_INVALID_HANDLE };
    let accepted = poll_accept(&SERVERS, srv, deadline_after(timeout_ms), || {
        let (sock, _) = listener.sock.accept()?;
        sock.set_nonblocking(false)?;
        let _ = sock.set_nodelay(true);
        Ok(sock)
    });
    match accepted.and_then(|sock| server_open(&listener, sock)) {
        Ok(exchange) => EXCHANGES.insert_out(exchange, slot),
        Err(code) => code,
    }
}

/// Closes a listener (an `accept` blocked on it returns `ERR_INVALID_HANDLE`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_server_close(srv: i64) -> i32 {
    SERVERS.remove_status(srv)
}

/// A message handle holding a copy of the exchange's request.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_exchange_request(ex: i64, out: Option<&mut i64>) -> i32 {
    let Some(slot) = out else { return ERR_INVALID_ARG };
    match EXCHANGES.with(ex, |e| e.request.clone()) {
        Some(request) => MESSAGES.insert_out(request, slot),
        None => ERR_INVALID_HANDLE,
    }
}

// @sace-calls header_list
// @sace-calls reserved_header
// @sace-calls set_deadline
// @sace-calls wire_response
// @sace-calls wire_io_status
/// Writes the response for `exchange`.
fn server_respond(exchange: &mut Exchange, status: i64, headers: i64, body: i64) -> Result<(), i32> {
    let status = u16::try_from(status).ok().filter(|s| (200..=599).contains(s)).ok_or(ERR_INVALID_ARG)?;
    let fields = header_list(headers)?;
    if fields.iter().any(|(name, _)| reserved_header(name)) {
        return Err(ERR_INVALID_ARG);
    }
    let body = read_sal_bytes(body).ok_or(ERR_INVALID_ARG)?;
    exchange.conn.set_deadline(Instant::now().checked_add(SERVER_IO_TIMEOUT));
    let wire = wire_response(status, &fields, &body, exchange.request.method != "HEAD");
    exchange.conn.write_all(&wire).and_then(|()| exchange.conn.flush()).map_err(|e| wire_io_status(&e))
}

// @sace-calls server_respond
// @sace-calls finish
/// Sends `status` (200..=599) with `headers` and `body`, then closes the connection.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_respond(ex: i64, status: i64, headers: i64, body: i64) -> i32 {
    let Some(mut exchange) = EXCHANGES.remove(ex) else { return ERR_INVALID_HANDLE };
    let sent = server_respond(&mut exchange, status, headers, body);
    exchange.conn.finish();
    sent.map_or_else(|code| code, |()| ERR_OK)
}

// @sace-calls finish
/// Closes an exchange without a response.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_exchange_close(ex: i64) -> i32 {
    match EXCHANGES.remove(ex) {
        Some(exchange) => {
            exchange.conn.finish();
            ERR_OK
        }
        None => ERR_INVALID_HANDLE,
    }
}

// @sace-calls pending_count
/// Live listeners, exchanges, messages, header lists and pending requests.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_http_open_count() -> i64 {
    [SERVERS.live_count(), EXCHANGES.live_count(), MESSAGES.live_count(), HEADER_LISTS.live_count(), pending_count()]
        .into_iter()
        .fold(0_i64, i64::saturating_add)
}

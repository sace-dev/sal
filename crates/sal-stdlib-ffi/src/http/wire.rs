#![forbid(unsafe_code)]
//! HTTP/1.1 message framing (RFC 9112): head parsing with `httparse`, bodies framed by
//! `Content-Length`, `Transfer-Encoding: chunked` or connection close, and serialization.
//!
//! Every read is bounded: heads by [`MAX_HEAD_BYTES`] / [`MAX_HEADERS`], bodies by the caller's
//! cap (`ERR_LIMIT` as soon as a declared or accumulated size would pass it, before the bytes
//! are buffered), chunk-size lines and trailers by fixed limits. A message carrying both
//! `Content-Length` and `Transfer-Encoding`, or conflicting lengths, is rejected outright
//! (request-smuggling defense). A peer that closes mid-message is `ERR_HTTP_PROTOCOL`.

use crate::handles;
use super::url::HttpUrl;
use crate::handles::{ERR_IO, ERR_LIMIT, ERR_TIMEOUT};
use std::io::{self, ErrorKind, Read};

/// Largest accepted message head (request / status line plus headers).
pub const MAX_HEAD_BYTES: usize = 64 * 1024;

/// Most header fields in one message.
pub const MAX_HEADERS: usize = 128;

/// Socket read size.
const WIRE_CHUNK: usize = 16 * 1024;

/// Header fields in wire order as `(name, value)`.
pub type HeaderList = Vec<(String, String)>;

/// The status of a failed socket / TLS read or write.
#[must_use]
pub fn wire_io_status(err: &io::Error) -> i32 {
    if let Some(inner) = err.get_ref()
        && inner.is::<rustls::Error>()
    {
        return handles::ERR_HTTP_TLS;
    }
    match err.kind() {
        ErrorKind::WouldBlock | ErrorKind::TimedOut => ERR_TIMEOUT,
        ErrorKind::UnexpectedEof
        | ErrorKind::ConnectionReset
        | ErrorKind::ConnectionAborted
        | ErrorKind::BrokenPipe
        | ErrorKind::InvalidData => handles::ERR_HTTP_PROTOCOL,
        _ => ERR_IO,
    }
}

/// A buffered reader over one connection.
pub struct Inbound<'a, S: Read> {
    src: &'a mut S,
    buf: Vec<u8>,
    pos: usize,
}

impl<'a, S: Read> Inbound<'a, S> {
    /// A reader with an empty buffer.
    pub fn new(src: &'a mut S) -> Self {
        Self { src, buf: Vec::new(), pos: 0 }
    }

    /// The buffered, unconsumed bytes.
    fn pending(&self) -> &[u8] {
        self.buf.get(self.pos..).unwrap_or_default()
    }

    // @sace-calls wire_io_status
    /// Reads more bytes; `false` at end of stream.
    fn fill(&mut self) -> Result<bool, i32> {
        if self.pos == self.buf.len() {
            self.buf.clear();
            self.pos = 0;
        }
        let start = self.buf.len();
        self.buf.resize(start + WIRE_CHUNK, 0);
        loop {
            let got = self.buf.get_mut(start..).map_or(Ok(0), |room| self.src.read(room));
            match got {
                Ok(n) => {
                    self.buf.truncate(start + n);
                    return Ok(n > 0);
                }
                Err(err) if err.kind() == ErrorKind::Interrupted => {}
                Err(err) => {
                    self.buf.truncate(start);
                    return Err(wire_io_status(&err));
                }
            }
        }
    }

    // @sace-calls pending
    // @sace-calls fill
    /// The next message head through its blank line; `None` on a clean end of stream before
    /// any byte of it.
    ///
    /// # Errors
    /// `ERR_HTTP_PROTOCOL` past [`MAX_HEAD_BYTES`], on a truncated head, or at once when the
    /// first byte cannot start an HTTP/1.1 head (a TLS `ClientHello` sent to a plain port);
    /// read failures.
    pub fn read_head(&mut self) -> Result<Option<Vec<u8>>, i32> {
        loop {
            let pending = self.pending();
            if let Some(end) = pending.windows(4).position(|w| w == b"\r\n\r\n") {
                let head = pending.get(..end + 4).unwrap_or_default().to_vec();
                self.pos += end + 4;
                return Ok(Some(head));
            }
            let alien = pending.first().is_some_and(|b| !b.is_ascii_alphabetic() && *b != b'\r' && *b != b'\n');
            if alien || pending.len() > MAX_HEAD_BYTES {
                return Err(handles::ERR_HTTP_PROTOCOL);
            }
            if !self.fill()? {
                return if self.pending().is_empty() { Ok(None) } else { Err(handles::ERR_HTTP_PROTOCOL) };
            }
        }
    }

    // @sace-calls pending
    // @sace-calls fill
    /// One CRLF- (or LF-) terminated line without its terminator, at most `limit` bytes.
    fn read_line(&mut self, limit: usize) -> Result<Vec<u8>, i32> {
        loop {
            let pending = self.pending();
            if let Some(i) = pending.iter().position(|b| *b == b'\n') {
                let mut line = pending.get(..i).unwrap_or_default().to_vec();
                self.pos += i + 1;
                if line.last() == Some(&b'\r') {
                    line.pop();
                }
                return if line.len() > limit { Err(handles::ERR_HTTP_PROTOCOL) } else { Ok(line) };
            }
            if pending.len() > limit.saturating_add(2) || !self.fill()? {
                return Err(handles::ERR_HTTP_PROTOCOL);
            }
        }
    }

    // @sace-calls pending
    // @sace-calls fill
    /// Appends exactly `n` more bytes to `out`.
    fn take_into(&mut self, mut n: usize, out: &mut Vec<u8>) -> Result<(), i32> {
        while n > 0 {
            if self.pending().is_empty() && !self.fill()? {
                return Err(handles::ERR_HTTP_PROTOCOL);
            }
            let pending = self.pending();
            let k = n.min(pending.len());
            out.extend_from_slice(pending.get(..k).unwrap_or_default());
            self.pos += k;
            n -= k;
        }
        Ok(())
    }

    // @sace-calls pending
    // @sace-calls fill
    /// Appends everything up to end of stream to `out`, failing with `ERR_LIMIT` past `cap`.
    fn take_to_end(&mut self, cap: usize, out: &mut Vec<u8>) -> Result<(), i32> {
        loop {
            let pending = self.pending();
            if out.len().saturating_add(pending.len()) > cap {
                return Err(ERR_LIMIT);
            }
            out.extend_from_slice(pending);
            self.pos = self.buf.len();
            if !self.fill()? {
                return Ok(());
            }
        }
    }
}

/// How a message body is delimited.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Framing {
    /// No body.
    Empty,
    /// Exactly this many bytes.
    Length(u64),
    /// `Transfer-Encoding: chunked`.
    Chunked,
    /// Everything until the peer closes (responses only).
    UntilClose,
}

/// A `Content-Length` / chunk-size number: 1 to `max_digits` digits in `radix`.
fn wire_number(text: &[u8], radix: u32, max_digits: usize) -> Result<u64, i32> {
    let ok = !text.is_empty() && text.len() <= max_digits && text.iter().all(|b| char::from(*b).is_digit(radix));
    let text = std::str::from_utf8(text).ok().filter(|_| ok).ok_or(handles::ERR_HTTP_PROTOCOL)?;
    u64::from_str_radix(text, radix).map_err(|_| handles::ERR_HTTP_PROTOCOL)
}

// @sace-calls wire_number
/// The framing the headers declare, if any.
fn wire_header_framing(headers: &[(String, String)]) -> Result<Option<Framing>, i32> {
    let mut length: Option<u64> = None;
    let mut chunked: Option<bool> = None;
    for (name, value) in headers {
        if name.eq_ignore_ascii_case("transfer-encoding") {
            let last = value.rsplit(',').next().unwrap_or_default().trim();
            chunked = Some(last.eq_ignore_ascii_case("chunked"));
        } else if name.eq_ignore_ascii_case("content-length") {
            for part in value.split(',') {
                let n = wire_number(part.trim().as_bytes(), 10, 19)?;
                if length.is_some_and(|prev| prev != n) {
                    return Err(handles::ERR_HTTP_PROTOCOL);
                }
                length = Some(n);
            }
        }
    }
    match (chunked, length) {
        (Some(_), Some(_)) => Err(handles::ERR_HTTP_PROTOCOL),
        (Some(true), None) => Ok(Some(Framing::Chunked)),
        (Some(false), None) => Ok(Some(Framing::UntilClose)),
        (None, Some(n)) => Ok(Some(Framing::Length(n))),
        (None, None) => Ok(None),
    }
}

// @sace-calls wire_header_framing
/// The body framing of a response to a `HEAD` request (`head_request`) or another method.
///
/// # Errors
/// `ERR_HTTP_PROTOCOL` for contradictory or malformed framing headers.
pub fn response_framing(head_request: bool, status: u16, headers: &[(String, String)]) -> Result<Framing, i32> {
    if head_request || (100..200).contains(&status) || status == 204 || status == 304 {
        return Ok(Framing::Empty);
    }
    Ok(wire_header_framing(headers)?.unwrap_or(Framing::UntilClose))
}

// @sace-calls wire_header_framing
/// The body framing of a request (no body without a length or chunked coding).
///
/// # Errors
/// `ERR_HTTP_PROTOCOL` for contradictory, malformed or unsupported framing headers.
pub fn request_framing(headers: &[(String, String)]) -> Result<Framing, i32> {
    match wire_header_framing(headers)? {
        Some(Framing::UntilClose) => Err(handles::ERR_HTTP_PROTOCOL),
        Some(framing) => Ok(framing),
        None => Ok(Framing::Empty),
    }
}

// @sace-calls read_line
// @sace-calls wire_number
// @sace-calls take_into
/// Decodes a chunked body of at most `max` bytes, discarding trailers.
fn wire_read_chunked<S: Read>(rd: &mut Inbound<'_, S>, max: usize) -> Result<Vec<u8>, i32> {
    let mut out = Vec::new();
    loop {
        let line = rd.read_line(1024)?;
        let size_text = line.split(|b| *b == b';').next().unwrap_or_default().trim_ascii();
        let size = usize::try_from(wire_number(size_text, 16, 15)?).map_err(|_| ERR_LIMIT)?;
        if size == 0 {
            let mut trailer_bytes = 0_usize;
            loop {
                let trailer = rd.read_line(MAX_HEAD_BYTES)?;
                if trailer.is_empty() {
                    return Ok(out);
                }
                trailer_bytes += trailer.len();
                if trailer_bytes > MAX_HEAD_BYTES {
                    return Err(handles::ERR_HTTP_PROTOCOL);
                }
            }
        }
        if out.len().saturating_add(size) > max {
            return Err(ERR_LIMIT);
        }
        rd.take_into(size, &mut out)?;
        if !rd.read_line(0)?.is_empty() {
            return Err(handles::ERR_HTTP_PROTOCOL);
        }
    }
}

// @sace-calls take_into
// @sace-calls take_to_end
// @sace-calls wire_read_chunked
/// Reads a body with `framing`, failing with `ERR_LIMIT` past `max` bytes.
///
/// # Errors
/// `ERR_LIMIT`, `ERR_HTTP_PROTOCOL` or a read failure.
pub fn read_body<S: Read>(rd: &mut Inbound<'_, S>, framing: Framing, max: usize) -> Result<Vec<u8>, i32> {
    match framing {
        Framing::Empty => Ok(Vec::new()),
        Framing::Length(n) => {
            let n = usize::try_from(n).ok().filter(|n| *n <= max).ok_or(ERR_LIMIT)?;
            let mut out = Vec::with_capacity(n.min(1 << 20));
            rd.take_into(n, &mut out)?;
            Ok(out)
        }
        Framing::Chunked => wire_read_chunked(rd, max),
        Framing::UntilClose => {
            let mut out = Vec::new();
            rd.take_to_end(max, &mut out)?;
            Ok(out)
        }
    }
}

/// Owned `(name, value)` pairs; non-UTF-8 value bytes become U+FFFD.
fn wire_headers(headers: &[httparse::Header<'_>]) -> HeaderList {
    headers.iter().map(|h| (h.name.to_owned(), String::from_utf8_lossy(h.value).into_owned())).collect()
}

// @sace-calls wire_headers
/// `(status, headers)` of a response head.
///
/// # Errors
/// `ERR_HTTP_PROTOCOL` for a malformed head or more than [`MAX_HEADERS`] fields.
pub fn parse_response_head(head: &[u8]) -> Result<(u16, HeaderList), i32> {
    let mut slots = [httparse::EMPTY_HEADER; MAX_HEADERS];
    let mut resp = httparse::Response::new(&mut slots);
    match resp.parse(head) {
        Ok(httparse::Status::Complete(_)) => {}
        _ => return Err(handles::ERR_HTTP_PROTOCOL),
    }
    let status = resp.code.ok_or(handles::ERR_HTTP_PROTOCOL)?;
    Ok((status, wire_headers(resp.headers)))
}

// @sace-calls wire_headers
/// `(method, target, headers)` of a request head.
///
/// # Errors
/// `ERR_HTTP_PROTOCOL` for a malformed head or more than [`MAX_HEADERS`] fields.
pub fn parse_request_head(head: &[u8]) -> Result<(String, String, HeaderList), i32> {
    let mut slots = [httparse::EMPTY_HEADER; MAX_HEADERS];
    let mut req = httparse::Request::new(&mut slots);
    match req.parse(head) {
        Ok(httparse::Status::Complete(_)) => {}
        _ => return Err(handles::ERR_HTTP_PROTOCOL),
    }
    let method = req.method.ok_or(handles::ERR_HTTP_PROTOCOL)?.to_owned();
    let target = req.path.ok_or(handles::ERR_HTTP_PROTOCOL)?.to_owned();
    Ok((method, target, wire_headers(req.headers)))
}

/// Appends `name: value\r\n`.
fn wire_field(out: &mut Vec<u8>, name: &str, value: &str) {
    out.extend_from_slice(name.as_bytes());
    out.extend_from_slice(b": ");
    out.extend_from_slice(value.as_bytes());
    out.extend_from_slice(b"\r\n");
}

// @sace-calls wire_field
/// A complete `Connection: close` request (headers must already be validated).
#[must_use]
pub fn wire_request(method: &str, url: &HttpUrl, headers: &[(String, String)], body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(256 + body.len());
    out.extend_from_slice(format!("{method} {} HTTP/1.1\r\n", url.target).as_bytes());
    wire_field(&mut out, "Host", &url.host_header);
    if !headers.iter().any(|(n, _)| n.eq_ignore_ascii_case("user-agent")) {
        wire_field(&mut out, "User-Agent", "sal-stdlib-http/1.1.5");
    }
    if !body.is_empty() || matches!(method, "POST" | "PUT" | "PATCH") {
        wire_field(&mut out, "Content-Length", &body.len().to_string());
    }
    wire_field(&mut out, "Connection", "close");
    for (name, value) in headers {
        wire_field(&mut out, name, value);
    }
    out.extend_from_slice(b"\r\n");
    out.extend_from_slice(body);
    out
}

/// The reason phrase of common status codes (`""` otherwise, which RFC 9112 allows).
fn wire_reason(status: u16) -> &'static str {
    match status {
        200 => "OK",
        201 => "Created",
        204 => "No Content",
        301 => "Moved Permanently",
        302 => "Found",
        304 => "Not Modified",
        400 => "Bad Request",
        403 => "Forbidden",
        404 => "Not Found",
        405 => "Method Not Allowed",
        413 => "Content Too Large",
        500 => "Internal Server Error",
        503 => "Service Unavailable",
        _ => "",
    }
}

// @sace-calls wire_reason
// @sace-calls wire_field
/// A complete `Connection: close` response; `send_body: false` for `HEAD` (and statuses that
/// carry no body) keeps the declared `Content-Length` but omits the bytes.
#[must_use]
pub fn wire_response(status: u16, headers: &[(String, String)], body: &[u8], send_body: bool) -> Vec<u8> {
    let mut out = Vec::with_capacity(256 + body.len());
    out.extend_from_slice(format!("HTTP/1.1 {status} {}\r\n", wire_reason(status)).as_bytes());
    if status != 204 && status != 304 {
        wire_field(&mut out, "Content-Length", &body.len().to_string());
    }
    wire_field(&mut out, "Connection", "close");
    for (name, value) in headers {
        wire_field(&mut out, name, value);
    }
    out.extend_from_slice(b"\r\n");
    if send_body && status != 204 && status != 304 {
        out.extend_from_slice(body);
    }
    out
}

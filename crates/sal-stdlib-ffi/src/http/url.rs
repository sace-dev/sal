#![forbid(unsafe_code)]
//! `http://` / `https://` URL parsing and request-header validation.
//!
//! A URL may hold only visible ASCII (`0x21..=0x7E`): spaces, CR, LF, NUL, other controls and
//! raw UTF-8 are rejected (percent-encode them), so no URL can smuggle a header or a second
//! request line. User info (`user:pass@`) is rejected, a fragment is dropped, and an empty path
//! becomes `/`. Header names must be RFC 9110 tokens; values may not hold CR, LF, NUL or other
//! controls except HTAB.

use crate::handles;
use std::net::Ipv6Addr;

/// Longest accepted URL in bytes.
pub const MAX_URL_LEN: usize = 8192;

/// A parsed request URL.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HttpUrl {
    /// `https`.
    pub tls: bool,
    /// Lower-cased host name or IP address (IPv6 without brackets).
    pub host: String,
    /// TCP port (default 80 / 443).
    pub port: u16,
    /// The request target: path plus optional `?query`, always starting with `/`.
    pub target: String,
    /// The `Host` header value (`host`, `host:port`, `[v6]:port`).
    pub host_header: String,
}

/// Splits off a case-insensitive scheme prefix; `(tls, rest)`.
fn url_scheme(url: &str) -> Option<(bool, &str)> {
    for (prefix, tls) in [("https://", true), ("http://", false)] {
        if url.get(..prefix.len()).is_some_and(|p| p.eq_ignore_ascii_case(prefix)) {
            return url.get(prefix.len()..).map(|rest| (tls, rest));
        }
    }
    None
}

/// Whether `host` is a plausible DNS name or IPv4 address (letters, digits, `-`, `.`, `_`).
fn url_host_ok(host: &str) -> bool {
    !host.is_empty() && host.len() <= 253 && host.bytes().all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'.' | b'_'))
}

// @sace-calls url_host_ok
/// `(host, explicit port)` of an authority (`host`, `host:port`, `[v6]`, `[v6]:port`).
fn url_authority(authority: &str) -> Option<(String, Option<&str>)> {
    if let Some(rest) = authority.strip_prefix('[') {
        let (v6, after) = rest.split_once(']')?;
        v6.parse::<Ipv6Addr>().ok()?;
        let port = if after.is_empty() { None } else { Some(after.strip_prefix(':')?) };
        return Some((v6.to_ascii_lowercase(), port));
    }
    let (host, port) = match authority.split_once(':') {
        Some((host, port)) => (host, Some(port)),
        None => (authority, None),
    };
    url_host_ok(host).then(|| (host.to_ascii_lowercase(), port))
}

// @sace-calls url_scheme
// @sace-calls url_authority
/// Parses an absolute `http` / `https` URL.
///
/// # Errors
/// [`ERR_HTTP_INVALID_URL`] for anything else (see the module docs).
pub fn parse_url(url: &str) -> Result<HttpUrl, i32> {
    if url.len() > MAX_URL_LEN || !url.bytes().all(|b| (0x21..=0x7E).contains(&b)) {
        return Err(handles::ERR_HTTP_INVALID_URL);
    }
    let (tls, rest) = url_scheme(url).ok_or(handles::ERR_HTTP_INVALID_URL)?;
    let split = rest.find(['/', '?', '#']).unwrap_or(rest.len());
    let (authority, tail) = rest.split_at(split);
    if authority.is_empty() || authority.contains('@') {
        return Err(handles::ERR_HTTP_INVALID_URL);
    }
    let (host, port) = url_authority(authority).ok_or(handles::ERR_HTTP_INVALID_URL)?;
    let default_port = if tls { 443 } else { 80 };
    let port = match port {
        None => default_port,
        Some(p) if !p.is_empty() && p.len() <= 5 && p.bytes().all(|b| b.is_ascii_digit()) => {
            p.parse::<u16>().ok().filter(|p| *p != 0).ok_or(handles::ERR_HTTP_INVALID_URL)?
        }
        Some(_) => return Err(handles::ERR_HTTP_INVALID_URL),
    };
    let tail = tail.split_once('#').map_or(tail, |(before, _)| before);
    let target = if tail.starts_with('/') { tail.to_owned() } else { format!("/{tail}") };
    let shown = if host.contains(':') { format!("[{host}]") } else { host.clone() };
    let host_header = if port == default_port { shown } else { format!("{shown}:{port}") };
    Ok(HttpUrl { tls, host, port, target, host_header })
}

/// Whether `b` is an RFC 9110 `tchar`.
fn url_tchar(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b)
}

// @sace-calls url_tchar
/// Whether `name` is a valid header field name (a non-empty token).
#[must_use]
pub fn valid_header_name(name: &str) -> bool {
    !name.is_empty() && name.len() <= 256 && name.bytes().all(url_tchar)
}

/// Whether `value` is a valid header field value: no CR / LF / NUL / controls except HTAB.
#[must_use]
pub fn valid_header_value(value: &str) -> bool {
    value.len() <= 8192 && value.bytes().all(|b| b == b'\t' || (b >= 0x20 && b != 0x7F))
}

/// Framing and connection headers the library writes itself; callers may not set them.
#[must_use]
pub fn reserved_header(name: &str) -> bool {
    ["host", "content-length", "transfer-encoding", "connection"].iter().any(|r| name.eq_ignore_ascii_case(r))
}

/// Whether `method` is a supported request method.
#[must_use]
pub fn valid_method(method: &str) -> bool {
    matches!(method, "GET" | "POST" | "PUT" | "DELETE" | "PATCH" | "HEAD")
}

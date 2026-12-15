//! Plain HTTP/1.1: request / response round trips through the SAL-facing server, raw wire
//! servers for chunked, close-delimited and interim responses, body caps, timeouts, injection
//! defenses and zero leaked handles.

use super::{Req, accept, bind_plain, call, close_server, finish, open_count, request, respond, serial, start, text};
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_LIMIT, ERR_OK, ERR_TIMEOUT};
use sal_stdlib_ffi::http::message::{sal_std_http_headers_free, sal_std_http_headers_new, sal_std_http_headers_push};
use sal_stdlib_ffi::http::server::{sal_std_http_exchange_close, sal_std_http_respond};
use sal_stdlib_ffi::http::url::parse_url;
use sal_stdlib_ffi::handles;
use std::io::{Read, Write};
use std::net::{TcpListener, TcpStream};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

/// A one-shot raw server: reads one request head, writes `reply` verbatim, then closes.
/// Returns the port and the thread (which yields the request bytes).
fn raw_server(reply: &'static [u8]) -> (u16, JoinHandle<Vec<u8>>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind");
    let port = listener.local_addr().expect("addr").port();
    let job = thread::spawn(move || {
        let (mut sock, _) = listener.accept().expect("accept");
        let mut seen = Vec::new();
        let mut buf = [0_u8; 4096];
        while !seen.windows(4).any(|w| w == b"\r\n\r\n") {
            let n = sock.read(&mut buf).expect("read");
            if n == 0 {
                break;
            }
            seen.extend_from_slice(&buf[..n]);
        }
        sock.write_all(reply).expect("write");
        seen
    });
    (port, job)
}

// @sace-calls serial
// @sace-calls open_count
// @sace-calls bind_plain
// @sace-calls start
// @sace-calls accept
// @sace-calls respond
// @sace-calls finish
// @sace-calls close_server
// @sace-calls header
// @sace-calls get
#[test]
fn get_and_post_round_trip_with_custom_headers() {
    let _guard = serial();
    let before = open_count();
    let (srv, port) = bind_plain();
    let mut req = Req::get(format!("http://127.0.0.1:{port}/hello?x=1#frag"));
    req.headers = &[("X-Test", "yes"), ("Accept", "text/plain")];
    let pending = start(&req).expect("starts");
    let (ex, seen) = accept(srv, 5000).expect("accepts");
    assert_eq!((seen.method.as_str(), seen.path.as_str()), ("GET", "/hello?x=1"));
    assert_eq!(seen.header("x-test"), Some("yes"));
    assert_eq!(seen.header("host"), Some(format!("127.0.0.1:{port}").as_str()));
    assert!(!seen.is_tls && seen.group.is_empty());
    assert_eq!(respond(ex, 201, &[("X-Reply", "ok")], b"hi"), ERR_OK);
    let got = finish(pending).expect("response");
    assert_eq!((got.status, got.body.as_slice(), got.header("x-reply")), (201, &b"hi"[..], Some("ok")));
    assert!(!got.is_tls && !got.is_pq && got.group.is_empty() && got.cipher.is_empty());

    let body = vec![b'z'; 200_000];
    let req = Req { method: "POST", body: &body, ..Req::get(format!("http://localhost:{port}/upload")) };
    let pending = start(&req).expect("starts");
    let (ex, seen) = accept(srv, 5000).expect("accepts");
    assert_eq!((seen.method.as_str(), seen.body.len()), ("POST", 200_000));
    assert_eq!(respond(ex, 200, &[], &seen.body[..10]), ERR_OK);
    assert_eq!(finish(pending).expect("response").body, b"zzzzzzzzzz");
    close_server(srv);
    assert_eq!(open_count(), before);
}

// @sace-calls sal_bytes
#[test]
fn head_and_exchange_close_and_consumed_handles() {
    let _guard = serial();
    let before = open_count();
    let (srv, port) = bind_plain();
    let pending = start(&Req { method: "HEAD", ..Req::get(format!("http://127.0.0.1:{port}/")) }).expect("starts");
    let (ex, _) = accept(srv, 5000).expect("accepts");
    assert_eq!(respond(ex, 200, &[], b"body not sent"), ERR_OK);
    let got = finish(pending).expect("response");
    assert_eq!((got.body.len(), got.header("content-length")), (0, Some("13")));
    assert_eq!(sal_std_http_respond(ex, 200, 0, super::sal_bytes(b"")), ERR_INVALID_HANDLE, "respond consumed it");

    let pending = start(&Req::get(format!("http://127.0.0.1:{port}/drop"))).expect("starts");
    let (ex, _) = accept(srv, 5000).expect("accepts");
    assert_eq!(sal_std_http_exchange_close(ex), ERR_OK);
    assert_eq!(finish(pending).map(|m| m.status), Err(handles::ERR_HTTP_PROTOCOL), "no response at all");

    let pending = start(&Req::get(format!("http://127.0.0.1:{port}/bad-status"))).expect("starts");
    let (ex, _) = accept(srv, 5000).expect("accepts");
    assert_eq!(respond(ex, 99, &[], b""), ERR_INVALID_ARG);
    assert_eq!(sal_std_http_exchange_close(ex), ERR_INVALID_HANDLE, "a failed respond still consumes");
    assert!(finish(pending).is_err());
    close_server(srv);
    assert_eq!(open_count(), before);
}

// @sace-calls raw_server
// @sace-calls request
#[test]
fn chunked_close_delimited_and_interim_responses_decode() {
    let _guard = serial();
    let before = open_count();
    let (port, job) = raw_server(b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nhello\r\n6;ext=1\r\n world\r\n0\r\nX-Trailer: t\r\n\r\n");
    let got = request(&Req::get(format!("http://127.0.0.1:{port}/chunked"))).expect("chunked");
    assert_eq!(got.body, b"hello world");
    let seen = String::from_utf8(job.join().expect("server")).expect("ascii");
    assert!(seen.starts_with("GET /chunked HTTP/1.1\r\n") && seen.contains("Connection: close\r\n"), "{seen}");

    let (port, job) = raw_server(b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 200 OK\r\n\r\nuntil close");
    assert_eq!(request(&Req::get(format!("http://127.0.0.1:{port}/"))).expect("eof framed").body, b"until close");
    job.join().expect("server");

    let (port, job) = raw_server(b"HTTP/1.1 200 OK\r\nContent-Length: 3\r\nContent-Length: 4\r\n\r\nabcd");
    assert_eq!(request(&Req::get(format!("http://127.0.0.1:{port}/"))).map(|m| m.status), Err(handles::ERR_HTTP_PROTOCOL));
    job.join().expect("server");

    let (port, job) = raw_server(b"HTTP/1.1 200 OK\r\nContent-Length: 10\r\n\r\nshort");
    assert_eq!(request(&Req::get(format!("http://127.0.0.1:{port}/"))).map(|m| m.status), Err(handles::ERR_HTTP_PROTOCOL), "truncated");
    job.join().expect("server");
    assert_eq!(open_count(), before);
}

#[test]
fn max_body_bytes_caps_every_framing() {
    let _guard = serial();
    let before = open_count();
    let replies: [&'static [u8]; 3] = [
        b"HTTP/1.1 200 OK\r\nContent-Length: 2048\r\n\r\n",
        b"HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n400\r\n",
        b"HTTP/1.1 200 OK\r\n\r\n0123456789abcdefXYZ",
    ];
    for reply in replies {
        let (port, job) = raw_server(reply);
        let mut req = Req::get(format!("http://127.0.0.1:{port}/big"));
        req.max_body = 16;
        req.timeout_ms = 2000;
        let res = request(&req).map(|m| m.status);
        assert_eq!(res, Err(ERR_LIMIT), "{}", String::from_utf8_lossy(reply));
        job.join().expect("server");
    }
    let (srv, port) = bind_plain();
    let pending = start(&Req { max_body: 4, ..Req::get(format!("http://127.0.0.1:{port}/cap")) }).expect("starts");
    let (ex, _) = accept(srv, 5000).expect("accepts");
    assert_eq!(respond(ex, 200, &[], b"0123456789"), ERR_OK);
    assert_eq!(finish(pending).map(|m| m.status), Err(ERR_LIMIT), "Content-Length over the cap");
    close_server(srv);
    assert_eq!(open_count(), before);
}

#[test]
fn timeouts_and_refused_connections() {
    let _guard = serial();
    let before = open_count();
    let (srv, port) = bind_plain();
    let t0 = Instant::now();
    assert_eq!(accept(srv, 50).map(|(_, m)| m.status), Err(ERR_TIMEOUT));
    assert!(t0.elapsed() < Duration::from_secs(2));
    let mut req = Req::get(format!("http://127.0.0.1:{port}/slow"));
    req.timeout_ms = 200;
    let t0 = Instant::now();
    assert_eq!(request(&req).map(|m| m.status), Err(ERR_TIMEOUT), "nobody answers in time");
    assert!(t0.elapsed() < Duration::from_secs(3));
    close_server(srv);
    assert_eq!(accept(srv, 10).map(|(_, m)| m.status), Err(ERR_INVALID_HANDLE));

    let closed = TcpListener::bind("127.0.0.1:0").expect("bind").local_addr().expect("addr").port();
    assert_eq!(request(&Req::get(format!("http://127.0.0.1:{closed}/"))).map(|m| m.status), Err(handles::ERR_HTTP_CONNECT));
    assert_eq!(open_count(), before);
}

// @sace-calls text
// @sace-calls call
#[test]
fn injection_and_malformed_input_are_rejected() {
    let _guard = serial();
    let before = open_count();
    for url in ["http://127.0.0.1/a\r\nX-Evil: 1", "http://127.0.0.1/a b", "ftp://127.0.0.1/", "http://user:pw@127.0.0.1/", "http://127.0.0.1:0/", "http://127.0.0.1:99999/", "http:///x", "http://[::1/", "http://exämple.com/"] {
        assert_eq!(request(&Req::get(url.to_owned())).map(|m| m.status), Err(handles::ERR_HTTP_INVALID_URL), "{url:?}");
    }
    let list = sal_std_http_headers_new();
    assert_eq!(sal_std_http_headers_push(list, text("X-Ok"), text("a\r\nX-Evil: 1")), ERR_INVALID_ARG);
    assert_eq!(sal_std_http_headers_push(list, text("Bad Name"), text("v")), ERR_INVALID_ARG);
    assert_eq!(sal_std_http_headers_push(list, text(""), text("v")), ERR_INVALID_ARG);
    assert_eq!(sal_std_http_headers_free(list), ERR_OK);
    let mut req = Req::get("http://127.0.0.1:1/".to_owned());
    req.headers = &[("Content-Length", "5")];
    assert_eq!(request(&req).map(|m| m.status), Err(ERR_INVALID_ARG), "framing headers are the library's");
    let req = Req { method: "GET /x HTTP/1.1\r\n", ..Req::get("http://127.0.0.1:1/".to_owned()) };
    assert_eq!(request(&req).map(|m| m.status), Err(ERR_INVALID_ARG));

    let (srv, port) = bind_plain();
    let mut raw = TcpStream::connect(("127.0.0.1", port)).expect("connect");
    raw.write_all(b"GET / HTTP/1.1\r\nContent-Length: 1\r\nTransfer-Encoding: chunked\r\n\r\n").expect("write");
    assert_eq!(accept(srv, 5000).map(|(_, m)| m.status), Err(handles::ERR_HTTP_PROTOCOL), "smuggling-shaped request");
    let mut answer = String::new();
    let _ = raw.read_to_string(&mut answer);
    assert!(answer.starts_with("HTTP/1.1 400"), "{answer}");
    close_server(srv);
    assert_eq!(call(|o| super::sal_std_http_server_bind(text("not an address"), o)).0, ERR_INVALID_ARG);
    assert_eq!(open_count(), before);
}

#[test]
fn url_parsing_normalizes_targets_and_host_headers() {
    let url = parse_url("HTTPS://Example.COM?q=1").expect("valid");
    assert_eq!((url.tls, url.host.as_str(), url.port, url.target.as_str(), url.host_header.as_str()), (true, "example.com", 443, "/?q=1", "example.com"));
    let url = parse_url("http://[::1]:8080/p#f").expect("valid");
    assert_eq!((url.host.as_str(), url.port, url.target.as_str(), url.host_header.as_str()), ("::1", 8080, "/p", "[::1]:8080"));
    let url = parse_url("http://127.0.0.1:80").expect("valid");
    assert_eq!((url.target.as_str(), url.host_header.as_str()), ("/", "127.0.0.1"));
}

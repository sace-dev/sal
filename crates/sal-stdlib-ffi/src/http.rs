//! Hosted `stdlib::http`: an HTTP/1.1 client and server over plain TCP or post-quantum-first
//! TLS 1.3 (SAL 1.1.5 Wave 3B).

pub mod client;
pub mod conn;
pub mod message;
pub mod server;
pub mod tls_aead;
pub mod tls_hash;
pub mod tls_kx;
pub mod tls_provider;
pub mod tls_sign;
pub mod tls_verify;
pub mod url;
pub mod wire;

use crate::JitSymbol;

/// Every `stdlib::http` export, as registered with the `sal` JIT.
const HTTP_SYMBOLS: &[JitSymbol] = jit_symbols![
    message::sal_std_http_headers_new,
    message::sal_std_http_headers_push,
    message::sal_std_http_headers_free,
    message::sal_std_http_msg_status,
    message::sal_std_http_msg_method,
    message::sal_std_http_msg_path,
    message::sal_std_http_msg_header_count,
    message::sal_std_http_msg_header_name,
    message::sal_std_http_msg_header_value,
    message::sal_std_http_msg_body,
    message::sal_std_http_msg_tls_flags,
    message::sal_std_http_msg_tls_group,
    message::sal_std_http_msg_tls_cipher,
    message::sal_std_http_msg_close,
    client::sal_std_http_request,
    client::sal_std_http_request_start,
    client::sal_std_http_request_finish,
    server::sal_std_http_server_bind,
    server::sal_std_http_server_bind_tls,
    server::sal_std_http_server_port,
    server::sal_std_http_server_accept,
    server::sal_std_http_server_close,
    server::sal_std_http_exchange_request,
    server::sal_std_http_respond,
    server::sal_std_http_exchange_close,
    server::sal_std_http_open_count,
];

/// `sal_std_http_*` JIT exports.
#[must_use]
pub(crate) fn http_jit_symbols() -> &'static [JitSymbol] {
    HTTP_SYMBOLS
}

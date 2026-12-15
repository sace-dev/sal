#![forbid(unsafe_code)]
//! One HTTP connection: plain TCP or a `rustls` TLS 1.3 client / server stream, with a single
//! absolute deadline covering every read and write.

use crate::handles;
use super::tls_provider::{TlsPolicy, tls_enforce_policy, tls_error_status, tls_group_name, tls_suite_name};
use super::wire::wire_io_status;
use crate::handles::ERR_TIMEOUT;
use rustls::crypto::SupportedKxGroup;
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, ConnectionCommon, ServerConfig, ServerConnection, SideData, StreamOwned};
use std::io::{self, ErrorKind, Read, Write};
use std::net::{Shutdown, TcpStream, ToSocketAddrs};
use std::ops::DerefMut;
use std::sync::Arc;
use std::time::{Duration, Instant};

/// What a connection negotiated (all empty / `false` on plain HTTP).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TlsInfo {
    /// Whether the connection is TLS.
    pub is_tls: bool,
    /// The negotiated key-exchange group name (`"X25519MLKEM768"`, `"X25519"`).
    pub group: String,
    /// The negotiated cipher suite name.
    pub cipher: String,
}

impl TlsInfo {
    /// Whether the key exchange was post-quantum (`X25519MLKEM768`).
    #[must_use]
    pub fn is_post_quantum(&self) -> bool {
        self.is_tls && self.group == "X25519MLKEM768"
    }
}

/// Combined `Read + Write` object-safe bound for [`Transport::io_mut`].
trait ReadWrite: Read + Write {}

impl<T: Read + Write> ReadWrite for T {}

/// The transport under a [`Conn`].
enum Transport {
    Plain(TcpStream),
    Client(Box<StreamOwned<ClientConnection, TcpStream>>),
    Server(Box<StreamOwned<ServerConnection, TcpStream>>),
}

impl Transport {
    /// The transport as a single `Read + Write` stream.
    fn io_mut(&mut self) -> &mut dyn ReadWrite {
        match self {
            Self::Plain(sock) => sock,
            Self::Client(s) => s.as_mut(),
            Self::Server(s) => s.as_mut(),
        }
    }
}

/// A connection with a deadline.
pub struct Conn {
    transport: Transport,
    deadline: Option<Instant>,
    tls: TlsInfo,
}

/// Sets `sock`'s read / write timeouts to the time left before `deadline` (`None`: block).
fn conn_arm(sock: &TcpStream, deadline: Option<Instant>) -> io::Result<()> {
    let Some(end) = deadline else { return Ok(()) };
    let left = end.saturating_duration_since(Instant::now());
    if left.is_zero() {
        return Err(io::Error::from(ErrorKind::TimedOut));
    }
    let left = left.max(Duration::from_millis(1));
    sock.set_read_timeout(Some(left))?;
    sock.set_write_timeout(Some(left))
}

// @sace-calls conn_arm
/// Connects to `host:port`, trying every resolved address before `deadline`.
///
/// # Errors
/// `ERR_HTTP_CONNECT` (resolution or connect failure) or `ERR_TIMEOUT`.
pub fn conn_connect(host: &str, port: u16, deadline: Option<Instant>) -> Result<TcpStream, i32> {
    let addrs = (host, port).to_socket_addrs().map_err(|_| handles::ERR_HTTP_CONNECT)?;
    let mut status = handles::ERR_HTTP_CONNECT;
    for addr in addrs {
        let attempt = match deadline {
            Some(end) => match end.checked_duration_since(Instant::now()).filter(|d| !d.is_zero()) {
                Some(left) => TcpStream::connect_timeout(&addr, left),
                None => return Err(ERR_TIMEOUT),
            },
            None => TcpStream::connect(addr),
        };
        match attempt {
            Ok(sock) => {
                let _ = sock.set_nodelay(true);
                return Ok(sock);
            }
            Err(err) if matches!(err.kind(), ErrorKind::TimedOut | ErrorKind::WouldBlock) => status = ERR_TIMEOUT,
            Err(_) => {}
        }
    }
    Err(status)
}

// @sace-calls conn_arm
// @sace-calls tls_error_status
// @sace-calls wire_io_status
// @sace-calls tls_enforce_policy
// @sace-calls tls_group_name
// @sace-calls tls_suite_name
/// Drives a client or server TLS 1.3 handshake to completion, enforces `policy`, and builds a
/// [`Conn`].
fn conn_finish_tls<C, D>(
    conn: C,
    sock: TcpStream,
    policy: TlsPolicy,
    deadline: Option<Instant>,
    wrap: fn(Box<StreamOwned<C, TcpStream>>) -> Transport,
) -> Result<Conn, i32>
where
    C: DerefMut<Target = ConnectionCommon<D>>,
    D: SideData,
{
    let mut stream = StreamOwned::new(conn, sock);
    while stream.conn.is_handshaking() {
        conn_arm(&stream.sock, deadline).map_err(|_| ERR_TIMEOUT)?;
        if let Err(err) = stream.conn.complete_io(&mut stream.sock) {
            if let Some(tls_err) = err.get_ref().and_then(|inner| inner.downcast_ref::<rustls::Error>()) {
                return Err(tls_error_status(policy, tls_err));
            }
            return Err(match wire_io_status(&err) {
                ERR_TIMEOUT => ERR_TIMEOUT,
                _ => handles::ERR_HTTP_TLS,
            });
        }
    }
    tls_enforce_policy(policy, stream.conn.negotiated_key_exchange_group().map(SupportedKxGroup::name))?;
    let tls = TlsInfo {
        is_tls: true,
        group: stream.conn.negotiated_key_exchange_group().map(|g| tls_group_name(g.name())).unwrap_or_default(),
        cipher: stream.conn.negotiated_cipher_suite().map(|s| tls_suite_name(s.suite())).unwrap_or_default(),
    };
    Ok(Conn { transport: wrap(Box::new(stream)), deadline, tls })
}

/// Sends TLS `close_notify` (best effort) on either client or server side.
fn conn_close_tls<D>(conn: &mut ConnectionCommon<D>, sock: &mut TcpStream) {
    conn.send_close_notify();
    let _ = conn.complete_io(sock);
}

// @sace-calls conn_finish_tls
/// Runs a TLS 1.3 client handshake for `host` over `sock` and checks `policy`.
///
/// # Errors
/// `ERR_HTTP_INVALID_URL` for a host that is no valid server name, `ERR_POLICY`,
/// `ERR_HTTP_TLS` or `ERR_TIMEOUT`.
pub fn tls_client(sock: TcpStream, host: &str, config: Arc<ClientConfig>, policy: TlsPolicy, deadline: Option<Instant>) -> Result<Conn, i32> {
    let name = ServerName::try_from(host.to_owned()).map_err(|_| handles::ERR_HTTP_INVALID_URL)?;
    let tls = ClientConnection::new(config, name).map_err(|_| handles::ERR_HTTP_TLS)?;
    conn_finish_tls(tls, sock, policy, deadline, Transport::Client)
}

// @sace-calls conn_finish_tls
/// Runs a TLS 1.3 server handshake over an accepted `sock` and checks `policy`.
///
/// # Errors
/// `ERR_POLICY`, `ERR_HTTP_TLS` or `ERR_TIMEOUT`.
pub fn tls_server(sock: TcpStream, config: Arc<ServerConfig>, policy: TlsPolicy, deadline: Option<Instant>) -> Result<Conn, i32> {
    let tls = ServerConnection::new(config).map_err(|_| handles::ERR_HTTP_TLS)?;
    conn_finish_tls(tls, sock, policy, deadline, Transport::Server)
}

impl Conn {
    /// A plain TCP connection.
    #[must_use]
    pub fn plain(sock: TcpStream, deadline: Option<Instant>) -> Self {
        Self { transport: Transport::Plain(sock), deadline, tls: TlsInfo::default() }
    }

    /// What the connection negotiated.
    #[must_use]
    pub fn tls_info(&self) -> &TlsInfo {
        &self.tls
    }

    /// Replaces the deadline for every following read and write.
    pub fn set_deadline(&mut self, deadline: Option<Instant>) {
        self.deadline = deadline;
    }

    /// The underlying socket.
    fn socket(&self) -> &TcpStream {
        match &self.transport {
            Transport::Plain(sock) => sock,
            Transport::Client(s) => &s.sock,
            Transport::Server(s) => &s.sock,
        }
    }

    // @sace-calls conn_arm
    // @sace-calls conn_close_tls
    // @sace-calls socket
    /// Ends the connection: TLS `close_notify` (best effort), then a TCP half-close.
    pub fn finish(mut self) {
        let _ = conn_arm(self.socket(), self.deadline);
        match &mut self.transport {
            Transport::Plain(_) => {}
            Transport::Client(s) => conn_close_tls(&mut s.conn, &mut s.sock),
            Transport::Server(s) => conn_close_tls(&mut s.conn, &mut s.sock),
        }
        let _ = self.socket().shutdown(Shutdown::Write);
    }
}

impl Read for Conn {
    // @sace-calls conn_arm
    // @sace-calls socket
    // @sace-calls io_mut
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        conn_arm(self.socket(), self.deadline)?;
        self.transport.io_mut().read(buf)
    }
}

impl Write for Conn {
    // @sace-calls conn_arm
    // @sace-calls socket
    // @sace-calls io_mut
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        conn_arm(self.socket(), self.deadline)?;
        self.transport.io_mut().write(buf)
    }

    // @sace-calls conn_arm
    // @sace-calls socket
    // @sace-calls io_mut
    fn flush(&mut self) -> io::Result<()> {
        conn_arm(self.socket(), self.deadline)?;
        self.transport.io_mut().flush()
    }
}

#![forbid(unsafe_code)]
//! Thread-safe handle tables for hosted stdlib resources (files, sockets, processes, keys).
//!
//! SAL code never sees a Rust object, only an opaque non-zero `i64` handle. Handles start at
//! `1`, increase monotonically and are never reused, so a stale or double close always fails
//! with [`ERR_INVALID_HANDLE`] instead of hitting a newer resource (no ABA). `0` is never a
//! live handle; C-ABI exports use it as "no handle".

use std::collections::BTreeMap;
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Success.
pub const ERR_OK: i32 = 0;

/// Unknown, closed or stale handle.
pub const ERR_INVALID_HANDLE: i32 = 1;

/// Malformed argument (bad UTF-8, negative length, out-of-range value).
pub const ERR_INVALID_ARG: i32 = 2;

/// Operating-system I/O failure.
pub const ERR_IO: i32 = 3;

/// Missing file, key, row or host.
pub const ERR_NOT_FOUND: i32 = 4;

/// Denied by the operating system.
pub const ERR_PERMISSION: i32 = 5;

/// Deadline expired.
pub const ERR_TIMEOUT: i32 = 6;

/// End of stream.
pub const ERR_EOF: i32 = 7;

/// Cryptographic failure (bad tag, bad signature, bad key).
pub const ERR_CRYPTO: i32 = 8;

/// Refused by a stdlib policy (for example `PostQuantumStrict`).
pub const ERR_POLICY: i32 = 9;

/// `SQLite` error.
pub const ERR_SQL: i32 = 10;

/// A size, count or rate limit was hit.
pub const ERR_LIMIT: i32 = 11;

/// Malformed HTTP URL (bad scheme, host or port, user info, or control / non-ASCII byte).
pub const ERR_HTTP_INVALID_URL: i32 = 20;

/// HTTP name resolution or TCP connect failed.
pub const ERR_HTTP_CONNECT: i32 = 21;

/// HTTP TLS handshake or certificate verification failed (not a policy refusal).
pub const ERR_HTTP_TLS: i32 = 22;

/// HTTP peer sent a malformed HTTP/1.1 message or closed the connection mid-message.
pub const ERR_HTTP_PROTOCOL: i32 = 23;

/// Every error code with its stable name, in code order (`0..=11` shared, `20..=23` HTTP).
pub const ERROR_CODES: [(i32, &str); 16] = [
    (ERR_OK, "ok"),
    (ERR_INVALID_HANDLE, "invalid_handle"),
    (ERR_INVALID_ARG, "invalid_arg"),
    (ERR_IO, "io"),
    (ERR_NOT_FOUND, "not_found"),
    (ERR_PERMISSION, "permission"),
    (ERR_TIMEOUT, "timeout"),
    (ERR_EOF, "eof"),
    (ERR_CRYPTO, "crypto"),
    (ERR_POLICY, "policy"),
    (ERR_SQL, "sql"),
    (ERR_LIMIT, "limit"),
    (ERR_HTTP_INVALID_URL, "http_invalid_url"),
    (ERR_HTTP_CONNECT, "http_connect"),
    (ERR_HTTP_TLS, "http_tls"),
    (ERR_HTTP_PROTOCOL, "http_protocol"),
];

/// The stable name of error `code` (`"unknown"` for codes outside [`ERROR_CODES`]).
#[must_use]
pub fn error_name(code: i32) -> &'static str {
    ERROR_CODES.iter().find(|(c, _)| *c == code).map_or("unknown", |(_, name)| name)
}

/// Lock-protected state: the next handle to hand out and every live value.
struct HandleInner<T> {
    next: i64,
    live: BTreeMap<i64, T>,
}

/// A thread-safe map from never-reused `i64` handles to owned values of type `T`.
///
/// Closures passed to [`HandleTable::with`] / [`HandleTable::with_mut`] run under the table lock:
/// they must not call back into the same table (that would deadlock), and long blocking work
/// (network reads) should take the value out with [`HandleTable::remove`] or keep an inner lock.
pub struct HandleTable<T> {
    inner: Mutex<HandleInner<T>>,
}

impl<T> Default for HandleTable<T> {
    // @sace-calls new
    fn default() -> Self {
        Self::new()
    }
}

impl<T> HandleTable<T> {
    /// An empty table; `const`, so tables can be plain `static`s.
    #[must_use]
    pub const fn new() -> Self {
        Self { inner: Mutex::new(HandleInner { next: 1, live: BTreeMap::new() }) }
    }

    /// The lock, recovering from poisoning: a panic inside a caller's closure cannot break the
    /// table's own structure (the map and counter are only changed outside caller code).
    fn lock(&self) -> MutexGuard<'_, HandleInner<T>> {
        self.inner.lock().unwrap_or_else(PoisonError::into_inner)
    }

    // @sace-calls lock
    /// Stores `val` under a fresh handle. Returns `0` (and drops `val`) only once all
    /// `i64::MAX` handles have been handed out.
    pub fn insert(&self, val: T) -> i64 {
        let mut inner = self.lock();
        let handle = inner.next;
        let Some(next) = handle.checked_add(1) else { return 0 };
        inner.next = next;
        inner.live.insert(handle, val);
        handle
    }

    // @sace-calls insert
    /// Stores `val` under a fresh handle written to `slot`; [`ERR_LIMIT`] on exhaustion.
    pub fn insert_out(&self, val: T, slot: &mut i64) -> i32 {
        match self.insert(val) {
            0 => ERR_LIMIT,
            handle => {
                *slot = handle;
                ERR_OK
            }
        }
    }

    // @sace-calls lock
    /// Runs `f` on the live value of `h`; `None` if `h` is not live.
    pub fn with<R>(&self, h: i64, f: impl FnOnce(&T) -> R) -> Option<R> {
        self.lock().live.get(&h).map(f)
    }

    // @sace-calls lock
    /// Runs `f` on the live value of `h` mutably; `None` if `h` is not live.
    pub fn with_mut<R>(&self, h: i64, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        self.lock().live.get_mut(&h).map(f)
    }

    // @sace-calls lock
    /// Takes the value of `h` out of the table; `h` is dead from now on, forever.
    pub fn remove(&self, h: i64) -> Option<T> {
        self.lock().live.remove(&h)
    }

    // @sace-calls lock
    /// Takes the value of `h` out of the table only when `pred` holds for it (atomically, under
    /// the table lock); otherwise `None` and `h` stays live.
    pub fn remove_if(&self, h: i64, pred: impl FnOnce(&T) -> bool) -> Option<T> {
        let mut inner = self.lock();
        if inner.live.get(&h).is_some_and(pred) { inner.live.remove(&h) } else { None }
    }

    // @sace-calls lock
    /// The number of live values for which `pred` holds.
    pub fn count_where(&self, pred: impl Fn(&T) -> bool) -> usize {
        self.lock().live.values().filter(|v| pred(v)).count()
    }

    // @sace-calls remove
    /// Removes `h`, returning [`ERR_OK`] if it was live or [`ERR_INVALID_HANDLE`] otherwise.
    pub fn remove_status(&self, h: i64) -> i32 {
        self.remove(h).map_or(ERR_INVALID_HANDLE, |_| ERR_OK)
    }

    // @sace-calls lock
    /// Whether `h` is live.
    pub fn contains(&self, h: i64) -> bool {
        self.lock().live.contains_key(&h)
    }

    // @sace-calls lock
    /// The number of live handles.
    pub fn len(&self) -> usize {
        self.lock().live.len()
    }

    // @sace-calls len
    /// The number of live handles saturated to `i64` (for `*_open_count` exports).
    pub fn live_count(&self) -> i64 {
        i64::try_from(self.len()).unwrap_or(i64::MAX)
    }

    // @sace-calls lock
    /// Whether no handle is live.
    pub fn is_empty(&self) -> bool {
        self.lock().live.is_empty()
    }
}

/// A capped list-builder handle table (`proc` argv lists, `http` header lists, `sqlite` params).
pub struct ListTable<T> {
    table: HandleTable<Vec<T>>,
    cap: usize,
}

impl<T> ListTable<T> {
    /// An empty list table whose lists hold at most `cap` items.
    #[must_use]
    pub const fn new(cap: usize) -> Self {
        Self { table: HandleTable::new(), cap }
    }

    /// Allocates a new empty list (`0` on handle exhaustion).
    pub fn create(&self) -> i64 {
        self.table.insert(Vec::new())
    }

    /// Appends `item` to list `h` (`ERR_LIMIT` at cap, `ERR_INVALID_HANDLE` for unknown `h`).
    pub fn push(&self, h: i64, item: T) -> i32 {
        self.table
            .with_mut(h, |list| {
                if list.len() >= self.cap {
                    return ERR_LIMIT;
                }
                list.push(item);
                ERR_OK
            })
            .unwrap_or(ERR_INVALID_HANDLE)
    }

    /// Frees list `h` (`ERR_INVALID_HANDLE` if not live).
    pub fn free(&self, h: i64) -> i32 {
        self.table.remove_status(h)
    }

    /// The number of live list handles.
    pub fn live_count(&self) -> i64 {
        self.table.live_count()
    }
}

impl<T: Clone> ListTable<T> {
    /// A clone of list `h` (`0` means the empty list).
    ///
    /// # Errors
    /// [`ERR_INVALID_HANDLE`] for a non-zero handle that is not live.
    pub fn snapshot(&self, h: i64) -> Result<Vec<T>, i32> {
        if h == 0 {
            return Ok(Vec::new());
        }
        self.table.with(h, Clone::clone).ok_or(ERR_INVALID_HANDLE)
    }
}

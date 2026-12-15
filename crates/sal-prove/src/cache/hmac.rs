//! HMAC-SHA256 (RFC 2104) over `sha2`, canonical MAC text framing, symlink-safe atomic file
//! writes, and the per-user proof-cache key.
//!
//! Every cache entry carries a MAC under a 32-byte key private to the user
//! (`$SAL_CACHE_KEY_FILE`, else `~/.config/sal/cache.key`, created with fresh OS randomness and
//! mode 0600 on first use). An entry whose MAC does not verify (tampered, copied from another
//! machine, forged) is never trusted: its obligations are re-verified. The same key signs
//! `sal prove --emit-facts` files. A symlinked, non-regular, or (on Unix) group- or
//! world-accessible key file is refused.

use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

/// SHA-256 block size.
const HMAC_BLOCK: usize = 64;

/// Distinguishes temp files of concurrent writers in one process.
static ATOMIC_TMP: AtomicU64 = AtomicU64::new(0);

/// Lower-case hexadecimal encoding of `bytes`.
#[must_use]
pub fn encode_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(out, "{b:02x}");
    }
    out
}

/// `HMAC-SHA256(key, msg)`.
#[must_use]
pub fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k = [0u8; HMAC_BLOCK];
    if key.len() > HMAC_BLOCK {
        let d: [u8; 32] = Sha256::digest(key).into();
        k[..32].copy_from_slice(&d);
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let pad = |b: u8| k.map(|x| x ^ b);
    let mut inner = Sha256::new();
    inner.update(pad(0x36));
    inner.update(msg);
    let inner: [u8; 32] = inner.finalize().into();
    let mut outer = Sha256::new();
    outer.update(pad(0x5c));
    outer.update(inner);
    outer.finalize().into()
}

/// Constant-time equality of two MACs.
#[must_use]
pub fn hmac_eq(a: &[u8], b: &[u8]) -> bool {
    a.len() == b.len() && a.iter().zip(b).fold(0u8, |acc, (x, y)| acc | (x ^ y)) == 0
}

// @sace-calls hmac_sha256
// @sace-calls encode_hex
/// Hex HMAC-SHA256 of `domain || body` under `key`.
#[must_use]
pub fn domain_mac_hex(domain: &[u8], key: &[u8; 32], body: &str) -> String {
    let mut msg = Vec::with_capacity(domain.len() + body.len());
    msg.extend_from_slice(domain);
    msg.extend_from_slice(body.as_bytes());
    encode_hex(&hmac_sha256(key, &msg))
}

// @sace-calls domain_mac_hex
/// Appends a trailing `mac <hex>\n` line authenticating `domain || body` under `key`.
#[must_use]
pub fn sign_mac_text(domain: &[u8], key: &[u8; 32], body: &str) -> String {
    format!("{body}mac {}\n", domain_mac_hex(domain, key, body))
}

// @sace-calls domain_mac_hex
// @sace-calls hmac_eq
/// Verifies the trailing `mac <hex>\n` line of `text` under `domain` and `key`, returning
/// the authenticated body (including its trailing newline).
///
/// # Errors
/// Missing/malformed `mac` line, missing key, or MAC mismatch.
pub fn verify_mac_text(domain: &[u8], key: Option<&[u8; 32]>, text: &str) -> Result<String, String> {
    let Some((body, mac_line)) = text.strip_suffix('\n').and_then(|t| t.rsplit_once('\n')) else {
        return Err("unsigned or truncated text (no `mac` line)".to_string());
    };
    let Some(mac) = mac_line.strip_prefix("mac ") else {
        return Err("unauthenticated text (no `mac` line)".to_string());
    };
    let Some(k) = key else {
        return Err("no cache key to authenticate the entry".to_string());
    };
    let body = format!("{body}\n");
    if !hmac_eq(mac.as_bytes(), domain_mac_hex(domain, k, &body).as_bytes()) {
        return Err("MAC mismatch (tampered, forged, or signed with another key)".to_string());
    }
    Ok(body)
}

/// Refuses `path` when it or any directory from `root` down to it is a symlink (a missing
/// component is fine: nothing to follow).
pub(crate) fn check_no_symlinks(root: &Path, path: &Path) -> Result<(), String> {
    let mut at = root.to_path_buf();
    let rest = path.strip_prefix(root).map_err(|_| format!("{} is outside the cache", path.display()))?;
    for part in std::iter::once(None).chain(rest.components().map(Some)) {
        if let Some(c) = part {
            at.push(c);
        }
        if std::fs::symlink_metadata(&at).is_ok_and(|m| m.file_type().is_symlink()) {
            return Err(format!("{} is a symlink (refused)", at.display()));
        }
    }
    Ok(())
}

// @sace-calls check_no_symlinks
/// Atomically writes `bytes` to `path` under `root`, refusing symlinks before and after
/// creating parent directories.
pub(crate) fn atomic_write_no_symlinks(root: &Path, path: &Path, bytes: &[u8]) -> Result<(), String> {
    let dir = path.parent().ok_or("cache path has no parent")?;
    check_no_symlinks(root, path)?;
    std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    check_no_symlinks(root, path)?;
    let n = ATOMIC_TMP.fetch_add(1, Ordering::Relaxed);
    let tmp = dir.join(format!(".tmp{}-{n}", std::process::id()));
    std::fs::write(&tmp, bytes).and_then(|()| std::fs::rename(&tmp, path)).map_err(|e| {
        let _ = std::fs::remove_file(&tmp);
        format!("{}: {e}", path.display())
    })
}

/// Where the per-user key lives.
#[must_use]
pub fn hmac_key_path() -> Option<PathBuf> {
    if let Some(p) = std::env::var_os("SAL_CACHE_KEY_FILE") {
        return Some(PathBuf::from(p));
    }
    std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".config/sal/cache.key"))
}

/// 32 fresh random bytes from the OS (`/dev/urandom`).
fn hmac_fresh_key() -> Result<[u8; 32], String> {
    let mut k = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut k)).map_err(|e| format!("no OS randomness for the cache key: {e}"))?;
    Ok(k)
}

/// Refuses a key file that is a symlink, not a regular file, or (on Unix) group- or
/// world-accessible: anyone else able to read or swap it could forge cache entries and facts.
fn hmac_check_key_file(path: &Path) -> Result<(), String> {
    let meta = std::fs::symlink_metadata(path).map_err(|e| format!("{}: {e}", path.display()))?;
    if meta.file_type().is_symlink() {
        return Err(format!("{}: the key file is a symlink (refused)", path.display()));
    }
    if !meta.is_file() {
        return Err(format!("{}: the key file is not a regular file", path.display()));
    }
    #[cfg(unix)]
    {
        let mode = std::os::unix::fs::PermissionsExt::mode(&meta.permissions());
        if mode & 0o077 != 0 {
            return Err(format!("{}: the key file is group- or world-accessible (mode {:o}; `chmod 600` it)", path.display(), mode & 0o777));
        }
    }
    Ok(())
}

// @sace-calls hmac_check_key_file
/// Loads an existing key file at `path` (never creates one).
///
/// # Errors
/// A missing, symlinked, group/world-accessible, unreadable or malformed key file.
pub fn hmac_load_key_at(path: &Path) -> Result<[u8; 32], String> {
    hmac_check_key_file(path)?;
    let bytes = std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    <[u8; 32]>::try_from(bytes.as_slice()).map_err(|_| format!("{}: expected a 32-byte key", path.display()))
}

// @sace-calls hmac_key_path
// @sace-calls hmac_load_key_at
/// Loads the existing per-user key (for verification only: never creates one).
///
/// # Errors
/// As [`hmac_load_key_at`], or no key location.
pub fn hmac_load_key() -> Result<[u8; 32], String> {
    let path = hmac_key_path().ok_or("no $HOME or $SAL_CACHE_KEY_FILE for the proof-cache key")?;
    hmac_load_key_at(&path)
}

// @sace-calls hmac_key_path
// @sace-calls hmac_load_or_create_key_at
/// Loads the per-user key, creating it (mode 0600 on Unix) when missing.
///
/// # Errors
/// No home directory / key file setting, or as [`hmac_load_or_create_key_at`].
pub fn hmac_load_or_create_key() -> Result<[u8; 32], String> {
    let path = hmac_key_path().ok_or("no $HOME or $SAL_CACHE_KEY_FILE for the proof-cache key")?;
    hmac_load_or_create_key_at(&path)
}

// @sace-calls hmac_fresh_key
// @sace-calls hmac_load_key_at
/// Loads the key at `path`, creating it (mode 0600 on Unix) when missing.
///
/// # Errors
/// As [`hmac_load_key_at`] for an existing file, or no randomness / an unwritable location.
pub fn hmac_load_or_create_key_at(path: &Path) -> Result<[u8; 32], String> {
    if std::fs::symlink_metadata(path).is_ok() {
        return hmac_load_key_at(path);
    }
    let key = hmac_fresh_key()?;
    if let Some(dir) = path.parent() {
        std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    }
    let tmp = path.with_extension(format!("tmp{}", std::process::id()));
    let mut opts = std::fs::OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut opts, 0o600);
    let written = opts.open(&tmp).and_then(|mut f| std::io::Write::write_all(&mut f, &key));
    // Another process may have created the key concurrently: the first rename wins and
    // everyone re-reads the winner.
    let renamed = written.and_then(|()| if std::fs::symlink_metadata(path).is_ok() { Ok(()) } else { std::fs::rename(&tmp, path) });
    let _ = std::fs::remove_file(&tmp);
    renamed.map_err(|e| format!("{}: {e}", path.display()))?;
    hmac_load_key_at(path)
}

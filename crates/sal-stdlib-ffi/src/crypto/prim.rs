//! `stdlib::crypto` primitives: CSPRNG bytes, SHA-3 / SHAKE256 / BLAKE3, constant-time compare,
//! the single-use nonce table behind the linear SAL `must record EphemeralNonce`, and direct AEAD.
//!
//! Nonce single use is enforced twice: the SAL checker forces exactly one `take` of every
//! `EphemeralNonce`, and in Rust every consumer ([`take_nonce`]) removes the handle from
//! [`NONCES`] *before* doing anything else, so even raw FFI calls cannot reuse a nonce and a
//! failed seal still burns it.

use super::provider::{CryptoProvider, KEY_LEN, NONCE_LEN, provider};
use super::{Aead, ERR_INVALID_KEY, Res, bytes_arg, output_len, secret_arg};
use crate::ffi_helpers;
use crate::handles::{ERR_INVALID_HANDLE, ERR_LIMIT, HandleTable};
use zeroize::Zeroizing;

/// Every live, unused nonce.
static NONCES: HandleTable<[u8; NONCE_LEN]> = HandleTable::new();

// @sace-calls len
/// The number of live nonces.
pub(crate) fn nonce_count() -> i64 {
    i64::try_from(NONCES.len()).unwrap_or(i64::MAX)
}

// @sace-calls fill_random
/// `n` fresh CSPRNG bytes.
///
/// # Errors
///
/// `ERR_IO` if the operating-system CSPRNG fails.
pub fn random_vec(n: usize) -> Res<Zeroizing<Vec<u8>>> {
    let mut out = Zeroizing::new(vec![0_u8; n]);
    provider().fill_random(&mut out)?;
    Ok(out)
}

// @sace-calls remove
/// Consumes nonce `h`: it is dead from now on, whatever the caller does next.
///
/// # Errors
///
/// `ERR_INVALID_HANDLE` for an unknown, used or discarded nonce.
pub fn take_nonce(h: i64) -> Res<[u8; NONCE_LEN]> {
    NONCES.remove(h).ok_or(ERR_INVALID_HANDLE)
}

/// Constant-time equality of two byte strings (the lengths are public).
#[must_use]
pub fn ct_eq(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let diff = a.iter().zip(b).fold(0_u8, |acc, (x, y)| acc | (x ^ y));
    std::hint::black_box(diff) == 0
}

// @sace-calls output_len
// @sace-calls random_vec
// @sace-calls deliver_bytes
/// `n` CSPRNG bytes (`n <= 1 MiB`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_random_bytes(n: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, output_len(n).and_then(random_vec).map(|v| v.to_vec()))
}

// @sace-calls bytes_arg
// @sace-calls sha3_256
// @sace-calls deliver_bytes
/// SHA3-256 of `data`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_sha3_256(data: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, bytes_arg(data).map(|d| provider().sha3_256(&d).to_vec()))
}

// @sace-calls bytes_arg
// @sace-calls sha3_512
// @sace-calls deliver_bytes
/// SHA3-512 of `data`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_sha3_512(data: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, bytes_arg(data).map(|d| provider().sha3_512(&d).to_vec()))
}

// @sace-calls bytes_arg
// @sace-calls output_len
// @sace-calls shake256
// @sace-calls deliver_bytes
/// `n` bytes of SHAKE256 output over `data` (`n <= 1 MiB`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_shake256(data: i64, n: i64, out: Option<&mut i64>) -> i32 {
    let res = output_len(n).and_then(|n| {
        let data = bytes_arg(data)?;
        let mut buf = vec![0_u8; n];
        provider().shake256(&data, &mut buf);
        Ok(buf)
    });
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls bytes_arg
// @sace-calls blake3
// @sace-calls deliver_bytes
/// BLAKE3 (32 bytes) of `data`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_blake3(data: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, bytes_arg(data).map(|d| provider().blake3(&d).to_vec()))
}

// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls blake3_keyed
// @sace-calls deliver_bytes
/// Keyed BLAKE3 (a MAC / PRF) of `data` under 32-byte secret `key`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_blake3_keyed(key: i64, data: i64, out: Option<&mut i64>) -> i32 {
    let res = secret_arg(key).and_then(|key| {
        let key: Zeroizing<[u8; KEY_LEN]> = Zeroizing::new(key.as_slice().try_into().map_err(|_| ERR_INVALID_KEY)?);
        Ok(provider().blake3_keyed(&key, &bytes_arg(data)?).to_vec())
    });
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls bytes_arg
// @sace-calls ct_eq
/// `1` if `a` and `b` hold the same bytes (constant time in the contents), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_ct_eq(a: i64, b: i64) -> i64 {
    match (bytes_arg(a), bytes_arg(b)) {
        (Ok(a), Ok(b)) => i64::from(ct_eq(&a, &b)),
        _ => 0,
    }
}

// @sace-calls secret_arg
// @sace-calls ct_eq
/// `1` if secrets `a` and `b` are equal (constant time in the contents), else `0`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_secret_eq(a: i64, b: i64) -> i64 {
    match (secret_arg(a), secret_arg(b)) {
        (Ok(a), Ok(b)) => i64::from(ct_eq(&a, &b)),
        _ => 0,
    }
}

// @sace-calls fill_random
// @sace-calls insert
// @sace-calls deliver_int
/// A fresh CSPRNG 96-bit nonce; its handle through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_nonce_new(out: Option<&mut i64>) -> i32 {
    let mut nonce = [0_u8; NONCE_LEN];
    let res = provider().fill_random(&mut nonce).and_then(|()| match NONCES.insert(nonce) {
        0 => Err(ERR_LIMIT),
        h => Ok(h),
    });
    ffi_helpers::deliver_int(out, res)
}

// @sace-calls take_nonce
// @sace-calls crypto_status
/// Burns unused nonce `h` (`ERR_INVALID_HANDLE` if it was already used or discarded).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_nonce_discard(h: i64) -> i32 {
    ffi_helpers::status(take_nonce(h).map(|_| ()))
}

// @sace-calls nonce_count
/// The number of live nonces.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_nonce_open_count() -> i64 {
    nonce_count()
}

// @sace-calls random_vec
// @sace-calls deliver_secret
/// A fresh 32-byte AEAD key for algorithm id `alg`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_aead_keygen(alg: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_secret(out, Aead::from_id(alg).and_then(|_| random_vec(KEY_LEN)))
}

// @sace-calls take_nonce
// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls aead_seal
// @sace-calls deliver_bytes
/// Seals `plaintext` with `aad` under secret `key`, consuming nonce `nonce` first; returns
/// `nonce || ciphertext || tag`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_aead_seal(alg: i64, key: i64, nonce: i64, plaintext: i64, aad: i64, out: Option<&mut i64>) -> i32 {
    let nonce = take_nonce(nonce);
    let res = nonce.and_then(|nonce| {
        let alg = Aead::from_id(alg)?;
        let key = secret_arg(key)?;
        let sealed = provider().aead_seal(alg, &key, &nonce, &bytes_arg(aad)?, &bytes_arg(plaintext)?)?;
        let mut wire = nonce.to_vec();
        wire.extend_from_slice(&sealed);
        Ok(wire)
    });
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls aead_open
// @sace-calls deliver_bytes
/// Opens `ciphertext || tag` sealed under `nonce` and `aad`; `ERR_CRYPTO` on any tampering.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_aead_open(alg: i64, key: i64, nonce: i64, sealed: i64, aad: i64, out: Option<&mut i64>) -> i32 {
    let res = Aead::from_id(alg).and_then(|alg| {
        let key = secret_arg(key)?;
        let plain = provider().aead_open(alg, &key, &bytes_arg(nonce)?, &bytes_arg(aad)?, &bytes_arg(sealed)?)?;
        Ok(plain.to_vec())
    });
    ffi_helpers::deliver_bytes(out, res)
}

#![forbid(unsafe_code)]
//! The vendor-neutral [`CryptoProvider`] boundary and its default [`LibcruxProvider`].
//!
//! SAL's `stdlib::crypto` exports and `stdlib::http` TLS 1.3 stack call [`provider`]; swapping
//! a primitive means a new implementation of this trait, never a change to the SAL API or its
//! contracts.

use super::{Aead, ERR_CRYPTO, ERR_INVALID_KEY, Kem, Res, Sig, pq};
use crate::handles::{ERR_INVALID_ARG, ERR_IO};
use aes_gcm::aead::{Nonce, Tag};
use aes_gcm::{AeadInOut, Aes256Gcm, KeyInit};
use sha2::Sha256;
use zeroize::{Zeroize, Zeroizing};

/// AEAD / BLAKE3 key length in bytes.
pub const KEY_LEN: usize = 32;

/// AEAD nonce length in bytes.
pub const NONCE_LEN: usize = 12;

/// AEAD tag length in bytes.
pub const TAG_LEN: usize = 16;

/// Every primitive `stdlib::crypto` and TLS 1.3 need. Secrets come in as slices the caller
/// zeroizes and go out in `Zeroizing` buffers; failures are [`crate::handles`] statuses.
pub trait CryptoProvider {
    /// Fills `out` from the operating-system CSPRNG (`ERR_IO` if it is unavailable).
    ///
    /// # Errors
    ///
    /// `ERR_IO` when the CSPRNG fails.
    fn fill_random(&self, out: &mut [u8]) -> Res<()>;
    /// SHA3-256 (FIPS 202).
    fn sha3_256(&self, data: &[u8]) -> [u8; 32];
    /// SHA3-512 (FIPS 202).
    fn sha3_512(&self, data: &[u8]) -> [u8; 64];
    /// SHAKE256 (FIPS 202) with `out.len()` output bytes.
    fn shake256(&self, data: &[u8], out: &mut [u8]);
    /// BLAKE3 (256-bit output).
    fn blake3(&self, data: &[u8]) -> [u8; 32];
    /// BLAKE3 keyed hash.
    fn blake3_keyed(&self, key: &[u8; KEY_LEN], data: &[u8]) -> [u8; 32];
    /// HKDF-SHA256 extract-and-expand into `out` (RFC 5869).
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_ARG` when `out` is longer than HKDF-SHA256 allows.
    fn hkdf_sha256(&self, salt: &[u8], ikm: &[u8], info: &[u8], out: &mut [u8]) -> Res<()>;
    /// AEAD encryption: `ciphertext || tag`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` / `ERR_INVALID_ARG` for a bad key / nonce length, `ERR_CRYPTO` otherwise.
    fn aead_seal(&self, alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], plaintext: &[u8]) -> Res<Vec<u8>>;
    /// AEAD decryption of `ciphertext || tag`.
    ///
    /// # Errors
    ///
    /// `ERR_CRYPTO` on any authentication failure.
    fn aead_open(&self, alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], sealed: &[u8]) -> Res<Zeroizing<Vec<u8>>>;
    /// The public key of KEM secret key `secret`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for malformed key material.
    fn kem_public_key(&self, alg: Kem, secret: &[u8]) -> Res<Vec<u8>>;
    /// Deterministic encapsulation to `public` with encapsulation coins `coins`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for an invalid public key, `ERR_INVALID_ARG` for bad coins.
    fn kem_encapsulate(&self, alg: Kem, public: &[u8], coins: &[u8]) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)>;
    /// Decapsulation of `ciphertext`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` / `ERR_INVALID_ARG` for malformed inputs.
    fn kem_decapsulate(&self, alg: Kem, secret: &[u8], ciphertext: &[u8]) -> Res<Zeroizing<Vec<u8>>>;
    /// The signature secret key for key-generation seed `seed`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_ARG` for a seed of the wrong length.
    fn sig_secret_from_seed(&self, alg: Sig, seed: &[u8]) -> Res<Zeroizing<Vec<u8>>>;
    /// The verification key of signature secret key `secret`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for malformed key material.
    fn sig_public_key(&self, alg: Sig, secret: &[u8]) -> Res<Vec<u8>>;
    /// A hedged signature over `message` under FIPS 204/205 context string `context`.
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for a malformed key, `ERR_INVALID_ARG` for a context over 255 bytes.
    fn sign(&self, alg: Sig, secret: &[u8], message: &[u8], context: &[u8], rnd: &[u8; 32]) -> Res<Vec<u8>>;
    /// Signature verification.
    ///
    /// # Errors
    ///
    /// `ERR_CRYPTO` for an invalid signature, `ERR_INVALID_KEY` for a malformed key.
    fn verify(&self, alg: Sig, public: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> Res<()>;
    /// The X25519 public key of `secret` (RFC 7748).
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for a secret that is not 32 bytes.
    fn x25519_public(&self, secret: &[u8]) -> Res<[u8; 32]>;
    /// X25519 Diffie-Hellman (low-order peer points are rejected with `ERR_CRYPTO`).
    ///
    /// # Errors
    ///
    /// `ERR_INVALID_KEY` for malformed keys, `ERR_CRYPTO` for an all-zero shared secret.
    fn x25519_shared(&self, secret: &[u8], public: &[u8]) -> Res<Zeroizing<[u8; 32]>>;
}

/// Default provider built on `libcrux`, `slh-dsa`, `blake3` and `aes-gcm`.
#[derive(Debug, Default, Clone, Copy)]
pub struct LibcruxProvider;

/// The single active provider used by every `sal_std_crypto_*` export and TLS 1.3.
#[must_use]
pub fn provider() -> &'static LibcruxProvider {
    static DEFAULT: LibcruxProvider = LibcruxProvider;
    &DEFAULT
}

/// Copies a 32-byte key into a zeroizing array (`ERR_INVALID_KEY` on a length mismatch).
fn aead_key(key: &[u8]) -> Res<Zeroizing<[u8; KEY_LEN]>> {
    let mut out = Zeroizing::new([0_u8; KEY_LEN]);
    if key.len() != KEY_LEN {
        return Err(ERR_INVALID_KEY);
    }
    out.copy_from_slice(key);
    Ok(out)
}

/// Copies a 12-byte nonce (`ERR_INVALID_ARG` on a length mismatch).
fn aead_nonce(nonce: &[u8]) -> Res<[u8; NONCE_LEN]> {
    nonce.try_into().map_err(|_| ERR_INVALID_ARG)
}

/// Seals `buf` in place with an AES-GCM cipher (128 or 256) and returns the detached 16-byte tag.
///
/// # Errors
/// `ERR_INVALID_ARG` / `ERR_CRYPTO` on cipher failure.
pub(crate) fn aead_gcm_seal<C: AeadInOut>(cipher: &C, nonce: &[u8; NONCE_LEN], aad: &[u8], buf: &mut [u8]) -> Res<[u8; TAG_LEN]> {
    let nonce = Nonce::<C>::try_from(&nonce[..]).map_err(|_| ERR_INVALID_ARG)?;
    let tag: Tag<C> = cipher.encrypt_inout_detached(&nonce, aad, buf.into()).map_err(|_| ERR_CRYPTO)?;
    <[u8; TAG_LEN]>::try_from(tag.as_slice()).map_err(|_| ERR_CRYPTO)
}

/// Opens `buf` in place with an AES-GCM cipher (128 or 256) and detached `tag`.
///
/// # Errors
/// `ERR_CRYPTO` on authentication failure.
pub(crate) fn aead_gcm_open<C: AeadInOut>(cipher: &C, nonce: &[u8; NONCE_LEN], aad: &[u8], buf: &mut [u8], tag: &[u8]) -> Res<()> {
    let nonce = Nonce::<C>::try_from(&nonce[..]).map_err(|_| ERR_INVALID_ARG)?;
    let tag = Tag::<C>::try_from(tag).map_err(|_| ERR_CRYPTO)?;
    cipher.decrypt_inout_detached(&nonce, aad, buf.into(), &tag).map_err(|_| ERR_CRYPTO)
}

/// Seals `buf` in place with `libcrux-chacha20poly1305` and returns the detached 16-byte tag.
///
/// # Errors
/// `ERR_CRYPTO` on cipher failure.
pub(crate) fn chacha_seal_detached(key: &[u8; KEY_LEN], nonce: &[u8; NONCE_LEN], aad: &[u8], buf: &mut [u8]) -> Res<[u8; TAG_LEN]> {
    let mut plain = buf.to_vec();
    let mut tag = [0_u8; TAG_LEN];
    let res = libcrux_chacha20poly1305::encrypt_detached(key, &plain, buf, &mut tag, aad, nonce).map(|_| ()).map_err(|_| ERR_CRYPTO);
    plain.zeroize();
    res.map(|()| tag)
}

/// Opens `buf` in place with `libcrux-chacha20poly1305` and detached `tag`.
///
/// # Errors
/// `ERR_CRYPTO` on authentication failure.
pub(crate) fn chacha_open_detached(key: &[u8; KEY_LEN], nonce: &[u8; NONCE_LEN], aad: &[u8], buf: &mut [u8], tag: &[u8]) -> Res<()> {
    let tag = <&[u8; TAG_LEN]>::try_from(tag).map_err(|_| ERR_CRYPTO)?;
    let sealed = buf.to_vec();
    libcrux_chacha20poly1305::decrypt_detached(key, buf, &sealed, tag, aad, nonce).map(|_| ()).map_err(|_| ERR_CRYPTO)
}

// @sace-calls aead_key
// @sace-calls aead_nonce
// @sace-calls aead_gcm_seal
// @sace-calls chacha_seal_detached
/// `ciphertext || tag` for `alg`.
fn seal_with(alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], plaintext: &[u8]) -> Res<Vec<u8>> {
    let key = aead_key(key)?;
    let nonce = aead_nonce(nonce)?;
    let mut out = Vec::with_capacity(plaintext.len() + TAG_LEN);
    out.extend_from_slice(plaintext);
    let tag = match alg {
        Aead::ChaCha20Poly1305 => chacha_seal_detached(&key, &nonce, aad, &mut out)?,
        Aead::Aes256Gcm => {
            let cipher = Aes256Gcm::new_from_slice(key.as_slice()).map_err(|_| ERR_INVALID_KEY)?;
            aead_gcm_seal(&cipher, &nonce, aad, &mut out)?
        }
    };
    out.extend_from_slice(&tag);
    Ok(out)
}

// @sace-calls aead_key
// @sace-calls aead_nonce
// @sace-calls aead_gcm_open
// @sace-calls chacha_open_detached
/// The plaintext of `sealed` (`ciphertext || tag`); `ERR_CRYPTO` on any authentication failure.
fn open_with(alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], sealed: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    let key = aead_key(key)?;
    let nonce = aead_nonce(nonce)?;
    let body_len = sealed.len().checked_sub(TAG_LEN).ok_or(ERR_CRYPTO)?;
    let (body, tag) = sealed.split_at(body_len);
    let mut out = Zeroizing::new(body.to_vec());
    match alg {
        Aead::ChaCha20Poly1305 => chacha_open_detached(&key, &nonce, aad, &mut out, tag)?,
        Aead::Aes256Gcm => {
            let cipher = Aes256Gcm::new_from_slice(key.as_slice()).map_err(|_| ERR_INVALID_KEY)?;
            aead_gcm_open(&cipher, &nonce, aad, &mut out, tag)?;
        }
    }
    Ok(out)
}

// @sace-calls seal_with
// @sace-calls open_with
// @sace-calls pq_kem_public
// @sace-calls pq_kem_encapsulate
// @sace-calls pq_kem_decapsulate
// @sace-calls pq_sig_secret
// @sace-calls pq_sig_public
// @sace-calls pq_sign
// @sace-calls pq_verify
// @sace-calls pq_x25519_public
// @sace-calls pq_x25519_shared
impl CryptoProvider for LibcruxProvider {
    fn fill_random(&self, out: &mut [u8]) -> Res<()> {
        getrandom::fill(out).map_err(|_| ERR_IO)
    }

    fn sha3_256(&self, data: &[u8]) -> [u8; 32] {
        libcrux_sha3::sha256(data)
    }

    fn sha3_512(&self, data: &[u8]) -> [u8; 64] {
        libcrux_sha3::sha512(data)
    }

    fn shake256(&self, data: &[u8], out: &mut [u8]) {
        libcrux_sha3::shake256_ema(out, data);
    }

    fn blake3(&self, data: &[u8]) -> [u8; 32] {
        *blake3::hash(data).as_bytes()
    }

    fn blake3_keyed(&self, key: &[u8; KEY_LEN], data: &[u8]) -> [u8; 32] {
        *blake3::keyed_hash(key, data).as_bytes()
    }

    fn hkdf_sha256(&self, salt: &[u8], ikm: &[u8], info: &[u8], out: &mut [u8]) -> Res<()> {
        hkdf::Hkdf::<Sha256>::new(Some(salt), ikm).expand(info, out).map_err(|_| ERR_INVALID_ARG)
    }

    fn aead_seal(&self, alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], plaintext: &[u8]) -> Res<Vec<u8>> {
        seal_with(alg, key, nonce, aad, plaintext)
    }

    fn aead_open(&self, alg: Aead, key: &[u8], nonce: &[u8], aad: &[u8], sealed: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
        open_with(alg, key, nonce, aad, sealed)
    }

    fn kem_public_key(&self, alg: Kem, secret: &[u8]) -> Res<Vec<u8>> {
        pq::pq_kem_public(alg, secret)
    }

    fn kem_encapsulate(&self, alg: Kem, public: &[u8], coins: &[u8]) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)> {
        pq::pq_kem_encapsulate(alg, public, coins)
    }

    fn kem_decapsulate(&self, alg: Kem, secret: &[u8], ciphertext: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
        pq::pq_kem_decapsulate(alg, secret, ciphertext)
    }

    fn sig_secret_from_seed(&self, alg: Sig, seed: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
        pq::pq_sig_secret(alg, seed)
    }

    fn sig_public_key(&self, alg: Sig, secret: &[u8]) -> Res<Vec<u8>> {
        pq::pq_sig_public(alg, secret)
    }

    fn sign(&self, alg: Sig, secret: &[u8], message: &[u8], context: &[u8], rnd: &[u8; 32]) -> Res<Vec<u8>> {
        pq::pq_sign(alg, secret, message, context, rnd)
    }

    fn verify(&self, alg: Sig, public: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> Res<()> {
        pq::pq_verify(alg, public, message, context, signature)
    }

    fn x25519_public(&self, secret: &[u8]) -> Res<[u8; 32]> {
        pq::pq_x25519_public(secret)
    }

    fn x25519_shared(&self, secret: &[u8], public: &[u8]) -> Res<Zeroizing<[u8; 32]>> {
        pq::pq_x25519_shared(secret, public)
    }
}

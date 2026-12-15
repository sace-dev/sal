//! Quarantined classical interoperability: `stdlib::crypto::compat`.

use super::prim::random_vec;
use super::{ERR_CRYPTO, ERR_INVALID_KEY, ERR_POLICY, Policy, Res, bytes_arg, secret_arg};
use crate::ffi_helpers;
use p256::ecdsa::signature::{Signer, Verifier};
use rsa::pkcs1::DecodeRsaPublicKey;
use rsa::pkcs8::DecodePublicKey;
use rsa::traits::PublicKeyParts;
use sha2::{Digest, Sha256};
use zeroize::Zeroizing;

/// Ed25519 / P-256 secret key length.
pub const COMPAT_SECRET_LEN: usize = 32;

/// Smallest accepted RSA modulus in bits.
pub const MIN_RSA_BITS: usize = 2048;

/// Admits a compat call only under `HybridPreferred`.
///
/// # Errors
///
/// [`ERR_POLICY`] under `PostQuantumStrict` or for an unknown policy code.
pub fn compat_allowed(policy: i64) -> Res<()> {
    match Policy::from_code(policy)? {
        Policy::HybridPreferred => Ok(()),
        Policy::PostQuantumStrict => Err(ERR_POLICY),
    }
}

/// The 32-byte array of a compat secret key.
fn secret32(secret: &[u8]) -> Res<Zeroizing<[u8; COMPAT_SECRET_LEN]>> {
    let mut out = Zeroizing::new([0_u8; COMPAT_SECRET_LEN]);
    if secret.len() != COMPAT_SECRET_LEN {
        return Err(ERR_INVALID_KEY);
    }
    out.copy_from_slice(secret);
    Ok(out)
}

// @sace-calls secret32
/// An Ed25519 signing key.
fn ed25519_key(secret: &[u8]) -> Res<ed25519_dalek::SigningKey> {
    Ok(ed25519_dalek::SigningKey::from_bytes(&*secret32(secret)?))
}

/// A P-256 secret scalar.
fn p256_key(secret: &[u8]) -> Res<p256::SecretKey> {
    p256::SecretKey::from_slice(secret).map_err(|_| ERR_INVALID_KEY)
}

// @sace-calls compat_allowed
// @sace-calls random_vec
// @sace-calls deliver_secret
/// A fresh Ed25519 secret key (32-byte seed).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_ed25519_keygen(policy: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_secret(out, compat_allowed(policy).and_then(|()| random_vec(COMPAT_SECRET_LEN)))
}

// @sace-calls compat_allowed
// @sace-calls secret_arg
// @sace-calls ed25519_key
// @sace-calls deliver_bytes
/// The 32-byte Ed25519 public key of `secret`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_ed25519_public_key(policy: i64, secret: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| Ok(ed25519_key(&secret_arg(secret)?)?.verifying_key().to_bytes().to_vec()));
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls compat_allowed
// @sace-calls secret_arg
// @sace-calls ed25519_key
// @sace-calls bytes_arg
// @sace-calls deliver_bytes
/// The 64-byte Ed25519 signature of `message`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_ed25519_sign(policy: i64, secret: i64, message: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| {
        let key = ed25519_key(&secret_arg(secret)?)?;
        Ok(key.sign(&bytes_arg(message)?).to_bytes().to_vec())
    });
    ffi_helpers::deliver_bytes(out, res)
}

/// Strict Ed25519 verification (shared with TLS X.509 / `CertificateVerify`).
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a malformed public key, `ERR_CRYPTO` for a bad signature.
pub fn ed25519_verify(public: &[u8], message: &[u8], signature: &[u8]) -> Res<()> {
    let public = <[u8; 32]>::try_from(public).map_err(|_| ERR_INVALID_KEY)?;
    let key = ed25519_dalek::VerifyingKey::from_bytes(&public).map_err(|_| ERR_INVALID_KEY)?;
    let sig = ed25519_dalek::Signature::from_slice(signature).map_err(|_| ERR_CRYPTO)?;
    key.verify_strict(message, &sig).map_err(|_| ERR_CRYPTO)
}

// @sace-calls compat_allowed
// @sace-calls bytes_arg
// @sace-calls ed25519_verify
// @sace-calls crypto_status
/// `ERR_OK` for a valid Ed25519 signature, `ERR_CRYPTO` otherwise.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_ed25519_verify(policy: i64, public: i64, message: i64, signature: i64) -> i32 {
    ffi_helpers::status(compat_allowed(policy).and_then(|()| ed25519_verify(&bytes_arg(public)?, &bytes_arg(message)?, &bytes_arg(signature)?)))
}

// @sace-calls compat_allowed
// @sace-calls random_vec
// @sace-calls p256_key
// @sace-calls deliver_secret
/// A fresh P-256 secret scalar (32 bytes, big-endian, in `[1, n)`).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_p256_keygen(policy: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| {
        for _ in 0..16 {
            let candidate = random_vec(COMPAT_SECRET_LEN)?;
            if p256_key(&candidate).is_ok() {
                return Ok(candidate);
            }
        }
        Err(ERR_CRYPTO)
    });
    ffi_helpers::deliver_secret(out, res)
}

// @sace-calls compat_allowed
// @sace-calls secret_arg
// @sace-calls p256_key
// @sace-calls deliver_bytes
/// The 65-byte uncompressed SEC1 P-256 public key of `secret`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_p256_public_key(policy: i64, secret: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| Ok(p256_key(&secret_arg(secret)?)?.public_key().to_sec1_bytes().to_vec()));
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls compat_allowed
// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls deliver_bytes
/// The deterministic (RFC 6979) ECDSA-P256-SHA256 signature `r || s` of `message`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_p256_sign(policy: i64, secret: i64, message: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| {
        let key = p256::ecdsa::SigningKey::from_slice(&secret_arg(secret)?).map_err(|_| ERR_INVALID_KEY)?;
        let sig: p256::ecdsa::Signature = key.sign(&bytes_arg(message)?);
        Ok(sig.to_bytes().to_vec())
    });
    ffi_helpers::deliver_bytes(out, res)
}

/// ECDSA-P256-SHA256 verification of a parsed `p256` signature against SEC1 `public`.
fn p256_verify_sig(public: &[u8], message: &[u8], sig: &p256::ecdsa::Signature) -> Res<()> {
    let key = p256::ecdsa::VerifyingKey::from_sec1_bytes(public).map_err(|_| ERR_INVALID_KEY)?;
    key.verify(message, sig).map_err(|_| ERR_CRYPTO)
}

// @sace-calls p256_verify_sig
/// ECDSA-P256-SHA256 verification of a 64-byte `r || s` signature.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a malformed public key, `ERR_CRYPTO` for a bad signature.
pub fn p256_verify(public: &[u8], message: &[u8], signature: &[u8]) -> Res<()> {
    let sig = p256::ecdsa::Signature::from_slice(signature).map_err(|_| ERR_CRYPTO)?;
    p256_verify_sig(public, message, &sig)
}

// @sace-calls p256_verify_sig
/// ECDSA-P256-SHA256 verification of a DER-encoded signature (for TLS X.509 / `CertificateVerify`).
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a malformed public key, `ERR_CRYPTO` for a bad signature.
pub(crate) fn p256_verify_der(public: &[u8], message: &[u8], signature_der: &[u8]) -> Res<()> {
    let sig = p256::ecdsa::Signature::from_der(signature_der).map_err(|_| ERR_CRYPTO)?;
    p256_verify_sig(public, message, &sig)
}

// @sace-calls compat_allowed
// @sace-calls bytes_arg
// @sace-calls p256_verify
// @sace-calls crypto_status
/// `ERR_OK` for a valid ECDSA-P256 signature, `ERR_CRYPTO` otherwise.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_p256_verify(policy: i64, public: i64, message: i64, signature: i64) -> i32 {
    ffi_helpers::status(compat_allowed(policy).and_then(|()| p256_verify(&bytes_arg(public)?, &bytes_arg(message)?, &bytes_arg(signature)?)))
}

// @sace-calls compat_allowed
// @sace-calls secret_arg
// @sace-calls p256_key
// @sace-calls bytes_arg
// @sace-calls deliver_secret
/// The 32-byte P-256 ECDH shared secret (x coordinate) with SEC1 peer key `peer`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_p256_ecdh(policy: i64, secret: i64, peer: i64, out: Option<&mut i64>) -> i32 {
    let res = compat_allowed(policy).and_then(|()| {
        let key = p256_key(&secret_arg(secret)?)?;
        let peer = p256::PublicKey::from_sec1_bytes(&bytes_arg(peer)?).map_err(|_| ERR_INVALID_KEY)?;
        Ok(Zeroizing::new(key.diffie_hellman(&peer).raw_secret_bytes().to_vec()))
    });
    ffi_helpers::deliver_secret(out, res)
}

/// Checks that an RSA public key meets [`MIN_RSA_BITS`].
fn rsa_check_bits(key: rsa::PublicKey) -> Res<rsa::PublicKey> {
    if key.size().saturating_mul(8) < MIN_RSA_BITS {
        return Err(ERR_INVALID_KEY);
    }
    Ok(key)
}

// @sace-calls rsa_check_bits
/// Decodes a PKCS#1 `RSAPublicKey` with a modulus of at least [`MIN_RSA_BITS`].
pub(crate) fn rsa_decode_pkcs1(der: &[u8]) -> Res<rsa::PublicKey> {
    rsa_check_bits(rsa::PublicKey::from_pkcs1_der(der).map_err(|_| ERR_INVALID_KEY)?)
}

/// Verifies an RSA-PSS signature under hash `D` (salt length = hash length).
pub(crate) fn rsa_pss_verify_key<D>(key: rsa::PublicKey, message: &[u8], signature: &[u8]) -> Res<()>
where
    D: Digest + rsa::signature::digest::FixedOutputReset + rsa::pkcs8::AssociatedOid,
{
    use rsa::signature::Verifier as _;
    let verifier = rsa::pss::VerifyingKey::<D>::new(key);
    let sig = rsa::pss::Signature::try_from(signature).map_err(|_| ERR_CRYPTO)?;
    verifier.verify(message, &sig).map_err(|_| ERR_CRYPTO)
}

// @sace-calls rsa_check_bits
// @sace-calls rsa_pss_verify_key
/// RSA-PSS-SHA256 verification (salt length 32) with a PKCS#1 or SPKI DER public key.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for an undecodable key or one under [`MIN_RSA_BITS`], `ERR_CRYPTO` for a bad
/// signature.
pub fn rsa_pss_verify(public_der: &[u8], message: &[u8], signature: &[u8]) -> Res<()> {
    let key = rsa::PublicKey::from_pkcs1_der(public_der)
        .or_else(|_| rsa::PublicKey::from_public_key_der(public_der))
        .map_err(|_| ERR_INVALID_KEY)?;
    rsa_pss_verify_key::<Sha256>(rsa_check_bits(key)?, message, signature)
}

// @sace-calls compat_allowed
// @sace-calls bytes_arg
// @sace-calls rsa_pss_verify
// @sace-calls crypto_status
/// `ERR_OK` for a valid RSA-PSS-SHA256 signature, `ERR_CRYPTO` otherwise (verify only).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_rsa_pss_verify(policy: i64, public_der: i64, message: i64, signature: i64) -> i32 {
    ffi_helpers::status(compat_allowed(policy).and_then(|()| rsa_pss_verify(&bytes_arg(public_der)?, &bytes_arg(message)?, &bytes_arg(signature)?)))
}

// @sace-calls compat_allowed
// @sace-calls bytes_arg
// @sace-calls deliver_bytes
/// SHA-256 of `data`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_compat_sha256(policy: i64, data: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, compat_allowed(policy).and_then(|()| Ok(Sha256::digest(bytes_arg(data)?).to_vec())))
}

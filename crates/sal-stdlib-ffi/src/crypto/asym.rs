//! `stdlib::crypto` key encapsulation (ML-KEM-768 / 1024, `X25519MLKEM768`) and
//! `SignedEnvelope` signatures (ML-DSA-65 / 87, SLH-DSA-SHA2-128s).
//!
//! The C ABI returns one value per call, so encapsulation is split without losing determinism:
//! `sal_std_crypto_kem_coins` draws secret encapsulation coins once, and
//! `sal_std_crypto_kem_encap_ciphertext` / `sal_std_crypto_kem_encap_secret` both re-run the
//! deterministic encapsulation over the same coins (the SAL wrapper `kemEncapsulate` builds
//! `KemEncap` from the pair, and the coins are scrubbed when they go out of scope).

use super::envelope::{SIGNED_FIPS_CONTEXT, check_version, signed_transcript};
use super::pq::{kem_coins_len, kem_secret_len, sig_seed_len};
use super::prim::random_vec;
use super::provider::{CryptoProvider, provider};
use super::{ENVELOPE_VERSION, ERR_POLICY, Kem, Res, Sig, bytes_arg, secret_arg};
use crate::ffi_helpers;
use zeroize::Zeroizing;

// @sace-calls kem_secret_len
// @sace-calls random_vec
// @sace-calls deliver_secret
/// A fresh KEM secret key (seed format) for algorithm id `alg`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_keygen(alg: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_secret(out, Kem::from_id(alg).and_then(|alg| random_vec(kem_secret_len(alg))))
}

// @sace-calls secret_arg
// @sace-calls kem_public_key
// @sace-calls deliver_bytes
/// The public key of KEM secret key `secret`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_public_key(alg: i64, secret: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, Kem::from_id(alg).and_then(|alg| provider().kem_public_key(alg, &secret_arg(secret)?)))
}

// @sace-calls kem_coins_len
// @sace-calls random_vec
// @sace-calls deliver_secret
/// Fresh secret encapsulation coins for algorithm id `alg`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_coins(alg: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_secret(out, Kem::from_id(alg).and_then(|alg| random_vec(kem_coins_len(alg))))
}

// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls kem_encapsulate
/// The deterministic encapsulation of `coins` to `public`.
fn encapsulate(alg: i64, public: i64, coins: i64) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)> {
    let alg = Kem::from_id(alg)?;
    let coins = secret_arg(coins)?;
    provider().kem_encapsulate(alg, &bytes_arg(public)?, &coins)
}

// @sace-calls encapsulate
// @sace-calls deliver_bytes
/// The KEM ciphertext for `coins` encapsulated to `public`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_encap_ciphertext(alg: i64, public: i64, coins: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, encapsulate(alg, public, coins).map(|(ct, _)| ct))
}

// @sace-calls encapsulate
// @sace-calls deliver_secret
/// The shared secret for `coins` encapsulated to `public`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_encap_secret(alg: i64, public: i64, coins: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_secret(out, encapsulate(alg, public, coins).map(|(_, ss)| ss))
}

// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls kem_decapsulate
// @sace-calls deliver_secret
/// The shared secret of `ciphertext` under KEM secret key `secret`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_kem_decapsulate(alg: i64, secret: i64, ciphertext: i64, out: Option<&mut i64>) -> i32 {
    let res = Kem::from_id(alg).and_then(|alg| {
        let secret = secret_arg(secret)?;
        provider().kem_decapsulate(alg, &secret, &bytes_arg(ciphertext)?)
    });
    ffi_helpers::deliver_secret(out, res)
}

// @sace-calls sig_seed_len
// @sace-calls random_vec
// @sace-calls sig_secret_from_seed
// @sace-calls deliver_secret
/// A fresh signature secret key for algorithm id `alg`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_sig_keygen(alg: i64, out: Option<&mut i64>) -> i32 {
    let res = Sig::from_id(alg).and_then(|alg| {
        let seed = random_vec(sig_seed_len(alg))?;
        provider().sig_secret_from_seed(alg, &seed)
    });
    ffi_helpers::deliver_secret(out, res)
}

// @sace-calls secret_arg
// @sace-calls sig_public_key
// @sace-calls deliver_bytes
/// The verification key of signature secret key `secret`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_sig_public_key(alg: i64, secret: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_bytes(out, Sig::from_id(alg).and_then(|alg| provider().sig_public_key(alg, &secret_arg(secret)?)))
}

// @sace-calls random_vec
// @sace-calls signed_transcript
// @sace-calls sign
/// Signs the canonical transcript of `(version 1, alg, key_id, context, payload)`.
///
/// # Errors
///
/// [`ERR_POLICY`] for an unknown algorithm, key / argument errors from the provider.
pub fn sign_envelope(alg: i64, secret: &[u8], key_id: u64, payload: &[u8], context: &[u8]) -> Res<Vec<u8>> {
    let alg = Sig::from_id(alg)?;
    let alg_id = u32::try_from(alg.alg_id()).map_err(|_| ERR_POLICY)?;
    let transcript = signed_transcript(ENVELOPE_VERSION, alg_id, key_id, context, payload);
    let rnd = random_vec(32)?;
    let rnd: Zeroizing<[u8; 32]> = Zeroizing::new(rnd.as_slice().try_into().map_err(|_| ERR_POLICY)?);
    provider().sign(alg, secret, &transcript, SIGNED_FIPS_CONTEXT, &rnd)
}

// @sace-calls check_version
// @sace-calls signed_transcript
// @sace-calls verify
/// Verifies a `SignedEnvelope` against the expected algorithm `alg`: an envelope naming another
/// algorithm or version fails closed with [`ERR_POLICY`], a bad signature is `ERR_CRYPTO`.
///
/// # Errors
///
/// See above.
#[allow(clippy::too_many_arguments)]
pub fn verify_envelope(alg: i64, public: &[u8], version: u32, alg_id: u32, key_id: u64, payload: &[u8], context: &[u8], signature: &[u8]) -> Res<()> {
    let alg = Sig::from_id(alg)?;
    check_version(version)?;
    if i64::from(alg_id) != alg.alg_id() {
        return Err(ERR_POLICY);
    }
    let transcript = signed_transcript(version, alg_id, key_id, context, payload);
    provider().verify(alg, public, &transcript, SIGNED_FIPS_CONTEXT, signature)
}

// @sace-calls secret_arg
// @sace-calls bytes_arg
// @sace-calls sign_envelope
// @sace-calls deliver_bytes
/// The signature of a `SignedEnvelope` over `payload` / `context` by key `key_id`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_sign_envelope(alg: i64, secret: i64, key_id: u64, payload: i64, context: i64, out: Option<&mut i64>) -> i32 {
    let res = secret_arg(secret).and_then(|secret| sign_envelope(alg, &secret, key_id, &bytes_arg(payload)?, &bytes_arg(context)?));
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls bytes_arg
/// The public bytes of four `Bytes` handles.
fn four_args(a: i64, b: i64, c: i64, d: i64) -> Res<[Vec<u8>; 4]> {
    Ok([bytes_arg(a)?, bytes_arg(b)?, bytes_arg(c)?, bytes_arg(d)?])
}

// @sace-calls four_args
// @sace-calls verify_envelope
// @sace-calls crypto_status
/// `ERR_OK` for a valid `SignedEnvelope`, `ERR_CRYPTO` for a forged or tampered one, `ERR_POLICY`
/// for an unknown or mismatched algorithm / version.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn sal_std_crypto_verify_envelope(
    alg: i64,
    public: i64,
    version: u32,
    alg_id: u32,
    key_id: u64,
    payload: i64,
    context: i64,
    signature: i64,
) -> i32 {
    let res = four_args(public, payload, context, signature)
        .and_then(|[public, payload, context, signature]| verify_envelope(alg, &public, version, alg_id, key_id, &payload, &context, &signature));
    ffi_helpers::status(res)
}

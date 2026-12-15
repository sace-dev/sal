#![forbid(unsafe_code)]
//! Post-quantum and hybrid key encapsulation and signatures behind [`super::provider`].

use super::provider::{CryptoProvider, provider};
use super::{ERR_CRYPTO, ERR_INVALID_KEY, Kem, Res, Sig};
use crate::handles::ERR_INVALID_ARG;
use libcrux_ecdh::{X25519PrivateKey, X25519PublicKey, x25519_derive, x25519_secret_to_public};
use libcrux_ml_dsa::{ml_dsa_65, ml_dsa_87};
use libcrux_ml_kem::{mlkem768, mlkem1024};
use slh_dsa::Sha2_128s;
use zeroize::{Zeroize, Zeroizing};

/// ML-KEM key-generation seed length (`d || z`).
pub const MLKEM_SEED_LEN: usize = 64;

/// ML-KEM encapsulation coins / shared-secret length.
pub const MLKEM_SS_LEN: usize = 32;

/// ML-KEM-768 encapsulation key length.
pub const MLKEM768_EK_LEN: usize = 1184;

/// ML-KEM-768 ciphertext length.
pub const MLKEM768_CT_LEN: usize = 1088;

/// X25519 scalar / point length.
pub const X25519_LEN: usize = 32;

/// ML-DSA key-generation seed length.
pub const MLDSA_SEED_LEN: usize = 32;

/// SLH-DSA-SHA2-128s security parameter `n` (seed / root length).
pub const SLH_N: usize = 16;

/// HKDF salt of the `X25519MLKEM768` combiner.
pub const HYBRID_SALT: &[u8] = b"SAL-X25519MLKEM768-v1";

/// HKDF info of the `X25519MLKEM768` combiner.
pub const HYBRID_INFO: &[u8] = b"sal.stdlib.crypto.kem.x25519mlkem768.shared-secret";

/// Validated ML-KEM encapsulation for either `mlkem768` or `mlkem1024`.
macro_rules! mlkem_encap_arm {
    ($mod:ident, $pk_ty:ident, $public:expr, $coins:expr) => {{
        let pk = $mod::$pk_ty::try_from($public).map_err(|_| ERR_INVALID_KEY)?;
        if !$mod::validate_public_key(&pk) {
            return Err(ERR_INVALID_KEY);
        }
        let (ct, ss) = $mod::encapsulate(&pk, *$coins);
        (ct.as_slice().to_vec(), ss)
    }};
}

/// ML-KEM decapsulation (`MlKemPrivateKey` zeroizes on drop) for either `mlkem768` or `mlkem1024`.
macro_rules! mlkem_decap_arm {
    ($mod:ident, $ct_ty:ident, $seed:expr, $ciphertext:expr) => {{
        let ct = $mod::$ct_ty::try_from($ciphertext).map_err(|_| ERR_INVALID_ARG)?;
        let kp = $mod::generate_key_pair(*$seed);
        $mod::decapsulate(kp.private_key(), &ct)
    }};
}

/// ML-DSA public key derivation for either `ml_dsa_65` or `ml_dsa_87` with key zeroization.
macro_rules! mldsa_pub_arm {
    ($mod:ident, $secret:expr) => {{
        let mut kp = $mod::generate_key_pair(*fixed::<MLDSA_SEED_LEN>($secret, ERR_INVALID_KEY)?);
        kp.signing_key.as_mut_slice().zeroize();
        Ok(kp.verification_key.as_slice().to_vec())
    }};
}

/// ML-DSA hedged signing for either `ml_dsa_65` or `ml_dsa_87` with key zeroization.
macro_rules! mldsa_sign_arm {
    ($mod:ident, $secret:expr, $message:expr, $context:expr, $rnd:expr) => {{
        let mut kp = $mod::generate_key_pair(*fixed::<MLDSA_SEED_LEN>($secret, ERR_INVALID_KEY)?);
        let sig = $mod::sign(&kp.signing_key, $message, $context, *$rnd);
        kp.signing_key.as_mut_slice().zeroize();
        sig.map(|s| s.as_slice().to_vec()).map_err(|_| ERR_INVALID_ARG)
    }};
}

/// ML-DSA signature verification for either `ml_dsa_65` or `ml_dsa_87`.
macro_rules! mldsa_verify_arm {
    ($mod:ident, $vk_ty:ident, $sig_ty:ident, $public:expr, $message:expr, $context:expr, $signature:expr) => {{
        let vk = $mod::$vk_ty::new($public.try_into().map_err(|_| ERR_INVALID_KEY)?);
        let sig = $mod::$sig_ty::new($signature.try_into().map_err(|_| ERR_CRYPTO)?);
        $mod::verify(&vk, $message, $context, &sig).map_err(|_| ERR_CRYPTO)
    }};
}

/// The secret-key length of `alg`.
#[must_use]
pub fn kem_secret_len(alg: Kem) -> usize {
    match alg {
        Kem::MlKem768 | Kem::MlKem1024 => MLKEM_SEED_LEN,
        Kem::X25519MlKem768 => MLKEM_SEED_LEN + X25519_LEN,
    }
}

/// The encapsulation-coins length of `alg`.
#[must_use]
pub fn kem_coins_len(alg: Kem) -> usize {
    match alg {
        Kem::MlKem768 | Kem::MlKem1024 => MLKEM_SS_LEN,
        Kem::X25519MlKem768 => MLKEM_SS_LEN + X25519_LEN,
    }
}

/// The key-generation seed length of `alg`.
#[must_use]
pub fn sig_seed_len(alg: Sig) -> usize {
    match alg {
        Sig::MlDsa65 | Sig::MlDsa87 => MLDSA_SEED_LEN,
        Sig::SlhDsa128s => 3 * SLH_N,
    }
}

/// A fixed-size copy of `bytes` that zeroizes on drop (`err` on a length mismatch).
fn fixed<const N: usize>(bytes: &[u8], err: i32) -> Res<Zeroizing<[u8; N]>> {
    let mut out = Zeroizing::new([0_u8; N]);
    if bytes.len() != N {
        return Err(err);
    }
    out.copy_from_slice(bytes);
    Ok(out)
}

// @sace-calls fixed
/// The ML-KEM public key for seed `seed` (768 unless `large`; private key zeroizes on drop).
fn mlkem_public(large: bool, seed: &[u8]) -> Res<Vec<u8>> {
    let seed = fixed::<MLKEM_SEED_LEN>(seed, ERR_INVALID_KEY)?;
    Ok(if large { mlkem1024::generate_key_pair(*seed).pk().to_vec() } else { mlkem768::generate_key_pair(*seed).pk().to_vec() })
}

// @sace-calls fixed
/// ML-KEM encapsulation to a validated public key: `(ciphertext, shared secret)`.
fn mlkem_encapsulate(large: bool, public: &[u8], coins: &[u8]) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)> {
    let coins = fixed::<MLKEM_SS_LEN>(coins, ERR_INVALID_ARG)?;
    let (ct, mut ss) = if large {
        mlkem_encap_arm!(mlkem1024, MlKem1024PublicKey, public, coins)
    } else {
        mlkem_encap_arm!(mlkem768, MlKem768PublicKey, public, coins)
    };
    let shared = Zeroizing::new(ss.to_vec());
    ss.zeroize();
    Ok((ct, shared))
}

// @sace-calls fixed
/// ML-KEM decapsulation with the key re-derived from `seed`.
fn mlkem_decapsulate(large: bool, seed: &[u8], ciphertext: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    let seed = fixed::<MLKEM_SEED_LEN>(seed, ERR_INVALID_KEY)?;
    let mut ss = if large {
        mlkem_decap_arm!(mlkem1024, MlKem1024Ciphertext, seed, ciphertext)
    } else {
        mlkem_decap_arm!(mlkem768, MlKem768Ciphertext, seed, ciphertext)
    };
    let shared = Zeroizing::new(ss.to_vec());
    ss.zeroize();
    Ok(shared)
}

/// The `X25519MLKEM768` combiner.
fn hybrid_combine(kem_shared: &[u8], dh_shared: &[u8; X25519_LEN], ephemeral: &[u8], recipient: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    let mut ikm = Zeroizing::new(Vec::with_capacity(kem_shared.len() + 3 * X25519_LEN));
    ikm.extend_from_slice(kem_shared);
    ikm.extend_from_slice(dh_shared);
    ikm.extend_from_slice(ephemeral);
    ikm.extend_from_slice(recipient);
    let mut out = Zeroizing::new(vec![0_u8; MLKEM_SS_LEN]);
    provider().hkdf_sha256(HYBRID_SALT, &ikm, HYBRID_INFO, &mut out)?;
    Ok(out)
}

// @sace-calls mlkem_encapsulate
// @sace-calls pq_x25519_public
// @sace-calls pq_x25519_shared
// @sace-calls hybrid_combine
/// `X25519MLKEM768` encapsulation: coins are ML-KEM `m` then the ephemeral X25519 scalar.
fn hybrid_encapsulate(public: &[u8], coins: &[u8]) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)> {
    let split = public.len().checked_sub(X25519_LEN).ok_or(ERR_INVALID_KEY)?;
    let (kem_pk, recipient) = public.split_at(split);
    if coins.len() != MLKEM_SS_LEN + X25519_LEN {
        return Err(ERR_INVALID_ARG);
    }
    let (m, eph) = coins.split_at(MLKEM_SS_LEN);
    let (mut ct, kem_shared) = mlkem_encapsulate(false, kem_pk, m)?;
    let ephemeral = pq_x25519_public(eph)?;
    let dh_shared = pq_x25519_shared(eph, recipient)?;
    let ss = hybrid_combine(&kem_shared, &dh_shared, &ephemeral, recipient)?;
    ct.extend_from_slice(&ephemeral);
    Ok((ct, ss))
}

// @sace-calls mlkem_decapsulate
// @sace-calls pq_x25519_public
// @sace-calls pq_x25519_shared
// @sace-calls hybrid_combine
/// `X25519MLKEM768` decapsulation.
fn hybrid_decapsulate(secret: &[u8], ciphertext: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    if secret.len() != MLKEM_SEED_LEN + X25519_LEN {
        return Err(ERR_INVALID_KEY);
    }
    let (seed, scalar) = secret.split_at(MLKEM_SEED_LEN);
    let split = ciphertext.len().checked_sub(X25519_LEN).ok_or(ERR_INVALID_ARG)?;
    let (kem_ct, ephemeral) = ciphertext.split_at(split);
    let kem_shared = mlkem_decapsulate(false, seed, kem_ct)?;
    let dh_shared = pq_x25519_shared(scalar, ephemeral)?;
    let recipient = pq_x25519_public(scalar)?;
    hybrid_combine(&kem_shared, &dh_shared, ephemeral, &recipient)
}

// @sace-calls mlkem_public
// @sace-calls pq_x25519_public
/// The public key of KEM secret key `secret`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a secret key of the wrong length.
pub fn pq_kem_public(alg: Kem, secret: &[u8]) -> Res<Vec<u8>> {
    match alg {
        Kem::MlKem768 => mlkem_public(false, secret),
        Kem::MlKem1024 => mlkem_public(true, secret),
        Kem::X25519MlKem768 => {
            if secret.len() != MLKEM_SEED_LEN + X25519_LEN {
                return Err(ERR_INVALID_KEY);
            }
            let (seed, scalar) = secret.split_at(MLKEM_SEED_LEN);
            let mut pk = mlkem_public(false, seed)?;
            pk.extend_from_slice(&pq_x25519_public(scalar)?);
            Ok(pk)
        }
    }
}

// @sace-calls mlkem_encapsulate
// @sace-calls hybrid_encapsulate
/// Deterministic encapsulation (see [`CryptoProvider::kem_encapsulate`]).
///
/// # Errors
///
/// `ERR_INVALID_KEY` for an invalid public key, `ERR_INVALID_ARG` for coins of the wrong length.
pub fn pq_kem_encapsulate(alg: Kem, public: &[u8], coins: &[u8]) -> Res<(Vec<u8>, Zeroizing<Vec<u8>>)> {
    match alg {
        Kem::MlKem768 => mlkem_encapsulate(false, public, coins),
        Kem::MlKem1024 => mlkem_encapsulate(true, public, coins),
        Kem::X25519MlKem768 => hybrid_encapsulate(public, coins),
    }
}

// @sace-calls mlkem_decapsulate
// @sace-calls hybrid_decapsulate
/// Decapsulation (see [`CryptoProvider::kem_decapsulate`]).
///
/// # Errors
///
/// `ERR_INVALID_KEY` / `ERR_INVALID_ARG` for malformed inputs.
pub fn pq_kem_decapsulate(alg: Kem, secret: &[u8], ciphertext: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    match alg {
        Kem::MlKem768 => mlkem_decapsulate(false, secret, ciphertext),
        Kem::MlKem1024 => mlkem_decapsulate(true, secret, ciphertext),
        Kem::X25519MlKem768 => hybrid_decapsulate(secret, ciphertext),
    }
}

// @sace-calls fixed
/// The X25519 public key of `secret`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a secret that is not 32 bytes.
pub fn pq_x25519_public(secret: &[u8]) -> Res<[u8; X25519_LEN]> {
    let raw = fixed::<X25519_LEN>(secret, ERR_INVALID_KEY)?;
    let mut sk = X25519PrivateKey::from(&*raw);
    let pk = x25519_secret_to_public(&sk).map(|p| p.0).map_err(|_| ERR_INVALID_KEY);
    sk.0.zeroize();
    pk
}

// @sace-calls fixed
/// X25519 Diffie-Hellman; an all-zero shared secret (low-order peer point) is `ERR_CRYPTO`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for malformed keys, `ERR_CRYPTO` for a low-order point.
pub fn pq_x25519_shared(secret: &[u8], public: &[u8]) -> Res<Zeroizing<[u8; X25519_LEN]>> {
    let raw = fixed::<X25519_LEN>(secret, ERR_INVALID_KEY)?;
    let peer = X25519PublicKey::try_from(public).map_err(|_| ERR_INVALID_KEY)?;
    let mut sk = X25519PrivateKey::from(&*raw);
    let shared = x25519_derive(&peer, &sk);
    sk.0.zeroize();
    let mut shared = shared.map_err(|_| ERR_CRYPTO)?;
    let out = Zeroizing::new(shared.0);
    shared.0.zeroize();
    if out.iter().fold(0_u8, |acc, b| acc | b) == 0 {
        return Err(ERR_CRYPTO);
    }
    Ok(out)
}

/// The signature secret key for `seed` (ML-DSA: the seed itself; SLH-DSA: the 64-byte key).
///
/// # Errors
///
/// `ERR_INVALID_ARG` for a seed of the wrong length.
pub fn pq_sig_secret(alg: Sig, seed: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
    if seed.len() != sig_seed_len(alg) {
        return Err(ERR_INVALID_ARG);
    }
    match alg {
        Sig::MlDsa65 | Sig::MlDsa87 => Ok(Zeroizing::new(seed.to_vec())),
        Sig::SlhDsa128s => {
            let sk = slh_dsa::SigningKey::<Sha2_128s>::slh_keygen_internal(&seed[..SLH_N], &seed[SLH_N..2 * SLH_N], &seed[2 * SLH_N..]);
            Ok(Zeroizing::new(sk.to_vec()))
        }
    }
}

// @sace-calls fixed
/// The verification key of signature secret key `secret`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for malformed key material.
pub fn pq_sig_public(alg: Sig, secret: &[u8]) -> Res<Vec<u8>> {
    match alg {
        Sig::MlDsa65 => mldsa_pub_arm!(ml_dsa_65, secret),
        Sig::MlDsa87 => mldsa_pub_arm!(ml_dsa_87, secret),
        Sig::SlhDsa128s => {
            let sk = slh_dsa::SigningKey::<Sha2_128s>::try_from(secret).map_err(|_| ERR_INVALID_KEY)?;
            let vk: &slh_dsa::VerifyingKey<Sha2_128s> = sk.as_ref();
            Ok(vk.to_vec())
        }
    }
}

// @sace-calls fixed
/// A hedged FIPS 204 / 205 signature over `message` with context string `context`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a malformed key, `ERR_INVALID_ARG` for a context over 255 bytes.
pub fn pq_sign(alg: Sig, secret: &[u8], message: &[u8], context: &[u8], rnd: &[u8; 32]) -> Res<Vec<u8>> {
    match alg {
        Sig::MlDsa65 => mldsa_sign_arm!(ml_dsa_65, secret, message, context, rnd),
        Sig::MlDsa87 => mldsa_sign_arm!(ml_dsa_87, secret, message, context, rnd),
        Sig::SlhDsa128s => {
            let sk = slh_dsa::SigningKey::<Sha2_128s>::try_from(secret).map_err(|_| ERR_INVALID_KEY)?;
            let sig = sk.try_sign_with_context(message, context, Some(&rnd[..SLH_N])).map_err(|_| ERR_INVALID_ARG)?;
            Ok(sig.to_vec())
        }
    }
}

/// FIPS 204 / 205 verification; any malformed or wrong signature is `ERR_CRYPTO`.
///
/// # Errors
///
/// `ERR_INVALID_KEY` for a public key of the wrong length, `ERR_CRYPTO` for a bad signature.
pub fn pq_verify(alg: Sig, public: &[u8], message: &[u8], context: &[u8], signature: &[u8]) -> Res<()> {
    match alg {
        Sig::MlDsa65 => mldsa_verify_arm!(ml_dsa_65, MLDSA65VerificationKey, MLDSA65Signature, public, message, context, signature),
        Sig::MlDsa87 => mldsa_verify_arm!(ml_dsa_87, MLDSA87VerificationKey, MLDSA87Signature, public, message, context, signature),
        Sig::SlhDsa128s => {
            let vk = slh_dsa::VerifyingKey::<Sha2_128s>::try_from(public).map_err(|_| ERR_INVALID_KEY)?;
            let sig = slh_dsa::Signature::<Sha2_128s>::try_from(signature).map_err(|_| ERR_CRYPTO)?;
            vk.try_verify_with_context(message, context, &sig).map_err(|_| ERR_CRYPTO)
        }
    }
}

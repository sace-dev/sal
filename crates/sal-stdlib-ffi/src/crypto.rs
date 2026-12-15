//! Hosted `stdlib::crypto` and `stdlib::crypto::compat` FFI exports (SAL 1.1.5 Wave 3A).
//!
//! Every primitive goes through one internal [`provider::CryptoProvider`] (default
//! [`provider::LibcruxProvider`]: `libcrux` ML-KEM / ML-DSA / X25519 / SHA-3 / ChaCha20-Poly1305,
//! `slh-dsa`, `blake3`, `aes-gcm`). No AWS-LC, no OpenSSL, no C crypto.

pub mod asym;
pub mod compat;
pub mod envelope;
pub mod keyring;
pub mod pq;
pub mod prim;
pub mod provider;

use crate::JitSymbol;
use crate::handles::{ERR_INVALID_ARG, ERR_LIMIT, ERR_NOT_FOUND, ERR_PERMISSION};
use crate::rt_bridge::read_sal_bytes;
use zeroize::Zeroizing;

pub use crate::handles::{ERR_CRYPTO, ERR_POLICY};

/// Key material is malformed (wrong length, not a valid point / key encoding).
pub const ERR_INVALID_KEY: i32 = ERR_PERMISSION;

/// No active key, or an envelope names a key id the ring never had.
pub const ERR_NO_KEY: i32 = ERR_NOT_FOUND;

/// `CryptoPolicy::PostQuantumStrict` (the default).
pub const POLICY_PQ_STRICT: i64 = 0;

/// `CryptoPolicy::HybridPreferred`.
pub const POLICY_HYBRID: i64 = 1;

/// AEAD algorithm id `ChaCha20Poly1305` (envelope `algId`).
pub const ALG_CHACHA20_POLY1305: i64 = 1;

/// AEAD algorithm id `Aes256Gcm`.
pub const ALG_AES256_GCM: i64 = 2;

/// Signature algorithm id `MlDsa65` (FIPS 204).
pub const ALG_ML_DSA_65: i64 = 16;

/// Signature algorithm id `MlDsa87` (FIPS 204).
pub const ALG_ML_DSA_87: i64 = 17;

/// Signature algorithm id `SlhDsa128s` (FIPS 205, SLH-DSA-SHA2-128s).
pub const ALG_SLH_DSA_128S: i64 = 18;

/// KEM algorithm id `MlKem768` (FIPS 203).
pub const ALG_ML_KEM_768: i64 = 32;

/// KEM algorithm id `MlKem1024` (FIPS 203).
pub const ALG_ML_KEM_1024: i64 = 33;

/// KEM algorithm id `X25519MlKem768` (hybrid, HKDF-SHA256 combiner).
pub const ALG_X25519_ML_KEM_768: i64 = 34;

/// The only envelope format version.
pub const ENVELOPE_VERSION: u32 = 1;

/// Largest generated output (`randomBytes`, `shake256`) in bytes.
pub const MAX_OUTPUT_BYTES: i64 = 1 << 20;

/// A crypto result: the value or a [`crate::handles`] status.
pub type Res<T> = Result<T, i32>;

/// A crypto policy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Policy {
    /// Post-quantum only; `compat` is rejected.
    PostQuantumStrict,
    /// Post-quantum first; classical `compat` algorithms are allowed.
    HybridPreferred,
}

/// An AEAD algorithm (32-byte keys, 12-byte nonces, 16-byte tags).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aead {
    ChaCha20Poly1305,
    Aes256Gcm,
}

/// A key-encapsulation mechanism.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kem {
    MlKem768,
    MlKem1024,
    X25519MlKem768,
}

/// A post-quantum signature algorithm.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Sig {
    MlDsa65,
    MlDsa87,
    SlhDsa128s,
}

impl Policy {
    /// The policy with code `code`; anything unknown fails closed.
    ///
    /// # Errors
    ///
    /// [`ERR_POLICY`] for an unknown code.
    pub fn from_code(code: i64) -> Res<Self> {
        match code {
            POLICY_PQ_STRICT => Ok(Self::PostQuantumStrict),
            POLICY_HYBRID => Ok(Self::HybridPreferred),
            _ => Err(ERR_POLICY),
        }
    }

    /// The stable code.
    #[must_use]
    pub fn policy_code(self) -> i64 {
        match self {
            Self::PostQuantumStrict => POLICY_PQ_STRICT,
            Self::HybridPreferred => POLICY_HYBRID,
        }
    }
}

impl Aead {
    /// The AEAD with algorithm id `id`.
    ///
    /// # Errors
    ///
    /// [`ERR_POLICY`] for an unknown id.
    pub fn from_id(id: i64) -> Res<Self> {
        match id {
            ALG_CHACHA20_POLY1305 => Ok(Self::ChaCha20Poly1305),
            ALG_AES256_GCM => Ok(Self::Aes256Gcm),
            _ => Err(ERR_POLICY),
        }
    }

    /// The stable algorithm id.
    #[must_use]
    pub fn alg_id(self) -> i64 {
        match self {
            Self::ChaCha20Poly1305 => ALG_CHACHA20_POLY1305,
            Self::Aes256Gcm => ALG_AES256_GCM,
        }
    }
}

impl Kem {
    /// The KEM with algorithm id `id`.
    ///
    /// # Errors
    ///
    /// [`ERR_POLICY`] for an unknown id.
    pub fn from_id(id: i64) -> Res<Self> {
        match id {
            ALG_ML_KEM_768 => Ok(Self::MlKem768),
            ALG_ML_KEM_1024 => Ok(Self::MlKem1024),
            ALG_X25519_ML_KEM_768 => Ok(Self::X25519MlKem768),
            _ => Err(ERR_POLICY),
        }
    }
}

impl Sig {
    /// The signature algorithm with id `id`.
    ///
    /// # Errors
    ///
    /// [`ERR_POLICY`] for an unknown id.
    pub fn from_id(id: i64) -> Res<Self> {
        match id {
            ALG_ML_DSA_65 => Ok(Self::MlDsa65),
            ALG_ML_DSA_87 => Ok(Self::MlDsa87),
            ALG_SLH_DSA_128S => Ok(Self::SlhDsa128s),
            _ => Err(ERR_POLICY),
        }
    }

    /// The stable algorithm id.
    #[must_use]
    pub fn alg_id(self) -> i64 {
        match self {
            Self::MlDsa65 => ALG_ML_DSA_65,
            Self::MlDsa87 => ALG_ML_DSA_87,
            Self::SlhDsa128s => ALG_SLH_DSA_128S,
        }
    }
}

/// The public bytes of SAL `Bytes` handle `h` (`ERR_INVALID_ARG` if invalid).
pub(crate) fn bytes_arg(h: i64) -> Res<Vec<u8>> {
    read_sal_bytes(h).ok_or(ERR_INVALID_ARG)
}

/// The bytes of SAL `Secret<Bytes>` handle `h` in a buffer zeroized on drop.
pub(crate) fn secret_arg(h: i64) -> Res<Zeroizing<Vec<u8>>> {
    read_sal_bytes(h).map(Zeroizing::new).ok_or(ERR_INVALID_ARG)
}

/// A non-negative byte count no larger than [`MAX_OUTPUT_BYTES`].
pub(crate) fn output_len(n: i64) -> Res<usize> {
    if n > MAX_OUTPUT_BYTES {
        return Err(ERR_LIMIT);
    }
    usize::try_from(n).map_err(|_| ERR_INVALID_ARG)
}

// @sace-calls nonce_count
// @sace-calls ring_count
/// Live nonces plus live key rings (for zero-leak assertions).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_open_count() -> i64 {
    prim::nonce_count().saturating_add(keyring::ring_count())
}

/// `sal_std_crypto_*` JIT exports, in name order (names are unique).
#[must_use]
pub(crate) fn crypto_jit_symbols() -> &'static [JitSymbol] {
    const ALL: &[JitSymbol] = jit_symbols![
        prim::sal_std_crypto_aead_keygen,
        prim::sal_std_crypto_aead_open,
        prim::sal_std_crypto_aead_seal,
        prim::sal_std_crypto_blake3,
        prim::sal_std_crypto_blake3_keyed,
        compat::sal_std_crypto_compat_ed25519_keygen,
        compat::sal_std_crypto_compat_ed25519_public_key,
        compat::sal_std_crypto_compat_ed25519_sign,
        compat::sal_std_crypto_compat_ed25519_verify,
        compat::sal_std_crypto_compat_p256_ecdh,
        compat::sal_std_crypto_compat_p256_keygen,
        compat::sal_std_crypto_compat_p256_public_key,
        compat::sal_std_crypto_compat_p256_sign,
        compat::sal_std_crypto_compat_p256_verify,
        compat::sal_std_crypto_compat_rsa_pss_verify,
        compat::sal_std_crypto_compat_sha256,
        prim::sal_std_crypto_ct_eq,
        asym::sal_std_crypto_kem_coins,
        asym::sal_std_crypto_kem_decapsulate,
        asym::sal_std_crypto_kem_encap_ciphertext,
        asym::sal_std_crypto_kem_encap_secret,
        asym::sal_std_crypto_kem_keygen,
        asym::sal_std_crypto_kem_public_key,
        keyring::sal_std_crypto_keyring_active_id,
        keyring::sal_std_crypto_keyring_close,
        keyring::sal_std_crypto_keyring_key_status,
        keyring::sal_std_crypto_keyring_new,
        keyring::sal_std_crypto_keyring_open,
        keyring::sal_std_crypto_keyring_open_count,
        keyring::sal_std_crypto_keyring_retire,
        keyring::sal_std_crypto_keyring_revoke,
        keyring::sal_std_crypto_keyring_rotate,
        keyring::sal_std_crypto_keyring_seal,
        prim::sal_std_crypto_nonce_discard,
        prim::sal_std_crypto_nonce_new,
        prim::sal_std_crypto_nonce_open_count,
        sal_std_crypto_open_count,
        prim::sal_std_crypto_random_bytes,
        prim::sal_std_crypto_secret_eq,
        prim::sal_std_crypto_sha3_256,
        prim::sal_std_crypto_sha3_512,
        prim::sal_std_crypto_shake256,
        asym::sal_std_crypto_sig_keygen,
        asym::sal_std_crypto_sig_public_key,
        asym::sal_std_crypto_sign_envelope,
        asym::sal_std_crypto_verify_envelope,
    ];
    ALL
}

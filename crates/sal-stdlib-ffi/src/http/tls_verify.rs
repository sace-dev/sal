#![forbid(unsafe_code)]
//! Signature verification for X.509 chains (`rustls-webpki`) and TLS 1.3 `CertificateVerify`,
//! sharing the underlying Ed25519, P-256 and RSA-2048+ verification helpers of
//! [`crate::crypto::compat`].

pub use crate::crypto::compat::MIN_RSA_BITS as RSA_MIN_BITS;
use crate::crypto::compat::{ed25519_verify, p256_verify_der, rsa_decode_pkcs1, rsa_pss_verify_key};
use rustls::SignatureScheme;
use rustls::crypto::WebPkiSupportedAlgorithms;
use rustls::pki_types::{AlgorithmIdentifier, InvalidSignature, SignatureVerificationAlgorithm, alg_id};
use sha2::{Digest, Sha256, Sha384, Sha512};

/// The `DigestInfo` DER prefix of SHA-256 (RFC 8017 section 9.2, note 1).
const DIGEST_INFO_SHA256: &[u8] = &[0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05, 0x00, 0x04, 0x20];

/// The `DigestInfo` DER prefix of SHA-384.
const DIGEST_INFO_SHA384: &[u8] = &[0x30, 0x41, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x02, 0x05, 0x00, 0x04, 0x30];

/// The `DigestInfo` DER prefix of SHA-512.
const DIGEST_INFO_SHA512: &[u8] = &[0x30, 0x51, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x03, 0x05, 0x00, 0x04, 0x40];

/// A SHA-2 variant used by an RSA signature algorithm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShaKind {
    /// SHA-256.
    Sha256,
    /// SHA-384.
    Sha384,
    /// SHA-512.
    Sha512,
}

impl ShaKind {
    /// The digest of `message` and its `DigestInfo` prefix.
    fn digest_info(self, message: &[u8]) -> (&'static [u8], Vec<u8>) {
        match self {
            Self::Sha256 => (DIGEST_INFO_SHA256, Sha256::digest(message).as_slice().to_vec()),
            Self::Sha384 => (DIGEST_INFO_SHA384, Sha384::digest(message).as_slice().to_vec()),
            Self::Sha512 => (DIGEST_INFO_SHA512, Sha512::digest(message).as_slice().to_vec()),
        }
    }
}

/// Ed25519 (RFC 8032) with strict verification (no small-order keys, canonical `S`).
#[derive(Debug)]
pub struct Ed25519Verify;

impl SignatureVerificationAlgorithm for Ed25519Verify {
    // @sace-calls ed25519_verify
    fn verify_signature(&self, public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), InvalidSignature> {
        ed25519_verify(public_key, message, signature).map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ED25519
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ED25519
    }
}

/// ECDSA over P-256 with SHA-256 and a DER-encoded signature.
#[derive(Debug)]
pub struct EcdsaP256Verify;

impl SignatureVerificationAlgorithm for EcdsaP256Verify {
    // @sace-calls p256_verify_der
    fn verify_signature(&self, public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), InvalidSignature> {
        p256_verify_der(public_key, message, signature).map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_P256
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::ECDSA_SHA256
    }
}

/// RSASSA-PKCS1-v1_5 verification (RFC 8017 section 8.2.2).
fn rsa_pkcs1_check(key: &rsa::PublicKey, prefix: &[u8], digest: &[u8], signature: &[u8]) -> Result<(), InvalidSignature> {
    use rsa::traits::PublicKeyParts;
    let k = key.size();
    let t_len = prefix.len() + digest.len();
    if signature.len() != k || k < t_len + 11 {
        return Err(InvalidSignature);
    }
    let s = rsa::BoxedUint::from_be_slice(signature, key.n_bits_precision()).map_err(|_| InvalidSignature)?;
    if s.cmp(key.n().as_ref()).is_ge() {
        return Err(InvalidSignature);
    }
    let m = s.pow_mod(key.e(), key.n_params().modulus());
    let wide = m.to_be_bytes();
    let em = wide.get(wide.len().saturating_sub(k)..).ok_or(InvalidSignature)?;
    let mut expected = Vec::with_capacity(k);
    expected.extend_from_slice(&[0x00, 0x01]);
    expected.resize(k - t_len - 1, 0xFF);
    expected.push(0x00);
    expected.extend_from_slice(prefix);
    expected.extend_from_slice(digest);
    if wide.iter().take(wide.len().saturating_sub(k)).all(|b| *b == 0) && em == expected.as_slice() {
        Ok(())
    } else {
        Err(InvalidSignature)
    }
}

/// RSA PKCS#1 v1.5 with a SHA-2 digest.
#[derive(Debug)]
pub struct RsaPkcs1Verify(pub ShaKind);

impl SignatureVerificationAlgorithm for RsaPkcs1Verify {
    // @sace-calls rsa_decode_pkcs1
    // @sace-calls digest_info
    // @sace-calls rsa_pkcs1_check
    fn verify_signature(&self, public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), InvalidSignature> {
        let key = rsa_decode_pkcs1(public_key).map_err(|_| InvalidSignature)?;
        let (prefix, digest) = self.0.digest_info(message);
        rsa_pkcs1_check(&key, prefix, &digest, signature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::RSA_ENCRYPTION
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        match self.0 {
            ShaKind::Sha256 => alg_id::RSA_PKCS1_SHA256,
            ShaKind::Sha384 => alg_id::RSA_PKCS1_SHA384,
            ShaKind::Sha512 => alg_id::RSA_PKCS1_SHA512,
        }
    }
}

/// RSA-PSS (MGF1 with the same hash, salt length = hash length) with SHA-256 or SHA-384.
#[derive(Debug)]
pub struct RsaPssVerify(pub ShaKind);

impl SignatureVerificationAlgorithm for RsaPssVerify {
    // @sace-calls rsa_decode_pkcs1
    // @sace-calls rsa_pss_verify_key
    fn verify_signature(&self, public_key: &[u8], message: &[u8], signature: &[u8]) -> Result<(), InvalidSignature> {
        let key = rsa_decode_pkcs1(public_key).map_err(|_| InvalidSignature)?;
        let res = match self.0 {
            ShaKind::Sha256 => rsa_pss_verify_key::<Sha256>(key, message, signature),
            ShaKind::Sha384 => rsa_pss_verify_key::<Sha384>(key, message, signature),
            ShaKind::Sha512 => rsa_pss_verify_key::<Sha512>(key, message, signature),
        };
        res.map_err(|_| InvalidSignature)
    }

    fn public_key_alg_id(&self) -> AlgorithmIdentifier {
        alg_id::RSA_ENCRYPTION
    }

    fn signature_alg_id(&self) -> AlgorithmIdentifier {
        match self.0 {
            ShaKind::Sha256 => alg_id::RSA_PSS_SHA256,
            ShaKind::Sha384 => alg_id::RSA_PSS_SHA384,
            ShaKind::Sha512 => alg_id::RSA_PSS_SHA512,
        }
    }
}

/// Ed25519.
pub static ED25519: &dyn SignatureVerificationAlgorithm = &Ed25519Verify;

/// ECDSA P-256 / SHA-256.
pub static ECDSA_P256_SHA256: &dyn SignatureVerificationAlgorithm = &EcdsaP256Verify;

/// RSA PKCS#1 v1.5 / SHA-256.
pub static RSA_PKCS1_SHA256: &dyn SignatureVerificationAlgorithm = &RsaPkcs1Verify(ShaKind::Sha256);

/// RSA PKCS#1 v1.5 / SHA-384.
pub static RSA_PKCS1_SHA384: &dyn SignatureVerificationAlgorithm = &RsaPkcs1Verify(ShaKind::Sha384);

/// RSA PKCS#1 v1.5 / SHA-512.
pub static RSA_PKCS1_SHA512: &dyn SignatureVerificationAlgorithm = &RsaPkcs1Verify(ShaKind::Sha512);

/// RSA-PSS / SHA-256.
pub static RSA_PSS_SHA256: &dyn SignatureVerificationAlgorithm = &RsaPssVerify(ShaKind::Sha256);

/// RSA-PSS / SHA-384.
pub static RSA_PSS_SHA384: &dyn SignatureVerificationAlgorithm = &RsaPssVerify(ShaKind::Sha384);

/// Every algorithm for certificate chains and TLS `CertificateVerify`.
pub static SUPPORTED_ALGORITHMS: WebPkiSupportedAlgorithms = WebPkiSupportedAlgorithms {
    all: &[ED25519, ECDSA_P256_SHA256, RSA_PSS_SHA256, RSA_PSS_SHA384, RSA_PKCS1_SHA256, RSA_PKCS1_SHA384, RSA_PKCS1_SHA512],
    mapping: &[
        (SignatureScheme::ED25519, &[ED25519]),
        (SignatureScheme::ECDSA_NISTP256_SHA256, &[ECDSA_P256_SHA256]),
        (SignatureScheme::RSA_PSS_SHA256, &[RSA_PSS_SHA256]),
        (SignatureScheme::RSA_PSS_SHA384, &[RSA_PSS_SHA384]),
        (SignatureScheme::RSA_PKCS1_SHA256, &[RSA_PKCS1_SHA256]),
        (SignatureScheme::RSA_PKCS1_SHA384, &[RSA_PKCS1_SHA384]),
        (SignatureScheme::RSA_PKCS1_SHA512, &[RSA_PKCS1_SHA512]),
    ],
};

#![forbid(unsafe_code)]
//! Server signing keys for TLS 1.3 `CertificateVerify`: Ed25519 (PKCS#8) and ECDSA P-256 /
//! SHA-256 (PKCS#8 or SEC1), loaded by [`SalKeyProvider`] from the server's key PEM.
//!
//! Each key also reports its `SubjectPublicKeyInfo`, so `rustls` rejects a certificate whose
//! public key does not match the private key when the server is bound.

use rustls::crypto::KeyProvider;
use rustls::pki_types::{PrivateKeyDer, SubjectPublicKeyInfoDer, alg_id};
use rustls::sign::{Signer, SigningKey, public_key_to_spki};
use rustls::{Error, SignatureAlgorithm, SignatureScheme};
use std::sync::Arc;

/// Loads Ed25519 and P-256 private keys.
#[derive(Debug)]
pub struct SalKeyProvider;

/// The provider's key loader (a `static` so a `CryptoProvider` can borrow it).
pub static KEY_PROVIDER: SalKeyProvider = SalKeyProvider;

/// The error for a key this provider cannot use.
fn sign_unsupported_key() -> Error {
    Error::General("unsupported private key: expected PKCS#8 Ed25519 or P-256 (PKCS#8 / SEC1)".into())
}

impl KeyProvider for SalKeyProvider {
    // @sace-calls sign_unsupported_key
    fn load_private_key(&self, key_der: PrivateKeyDer<'static>) -> Result<Arc<dyn SigningKey>, Error> {
        match &key_der {
            PrivateKeyDer::Pkcs8(der) => {
                use ed25519_dalek::pkcs8::DecodePrivateKey as _;
                let bytes = der.secret_pkcs8_der();
                if let Ok(key) = ed25519_dalek::SigningKey::from_pkcs8_der(bytes) {
                    return Ok(Arc::new(Ed25519Key(Arc::new(key))));
                }
                p256::ecdsa::SigningKey::from_pkcs8_der(bytes)
                    .map(|key| Arc::new(P256Key(Arc::new(key))) as Arc<dyn SigningKey>)
                    .map_err(|_| sign_unsupported_key())
            }
            PrivateKeyDer::Sec1(der) => p256::SecretKey::from_sec1_der(der.secret_sec1_der())
                .map(|key| Arc::new(P256Key(Arc::new(p256::ecdsa::SigningKey::from(key)))) as Arc<dyn SigningKey>)
                .map_err(|_| sign_unsupported_key()),
            _ => Err(sign_unsupported_key()),
        }
    }
}

/// An Ed25519 server key.
#[derive(Debug)]
struct Ed25519Key(Arc<ed25519_dalek::SigningKey>);

impl SigningKey for Ed25519Key {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        offered.contains(&SignatureScheme::ED25519).then(|| Box::new(Ed25519Signer(Arc::clone(&self.0))) as Box<dyn Signer>)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(public_key_to_spki(&alg_id::ED25519, self.0.verifying_key().to_bytes()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ED25519
    }
}

/// Signs one `CertificateVerify` with Ed25519.
#[derive(Debug)]
struct Ed25519Signer(Arc<ed25519_dalek::SigningKey>);

impl Signer for Ed25519Signer {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        use ed25519_dalek::Signer as _;
        Ok(self.0.sign(message).to_bytes().to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SignatureScheme::ED25519
    }
}

/// An ECDSA P-256 server key.
#[derive(Debug)]
struct P256Key(Arc<p256::ecdsa::SigningKey>);

impl SigningKey for P256Key {
    fn choose_scheme(&self, offered: &[SignatureScheme]) -> Option<Box<dyn Signer>> {
        offered
            .contains(&SignatureScheme::ECDSA_NISTP256_SHA256)
            .then(|| Box::new(P256Signer(Arc::clone(&self.0))) as Box<dyn Signer>)
    }

    fn public_key(&self) -> Option<SubjectPublicKeyInfoDer<'_>> {
        Some(public_key_to_spki(&alg_id::ECDSA_P256, self.0.verifying_key().to_sec1_bytes()))
    }

    fn algorithm(&self) -> SignatureAlgorithm {
        SignatureAlgorithm::ECDSA
    }
}

/// Signs one `CertificateVerify` with ECDSA P-256 / SHA-256 (RFC 6979 nonces, DER output).
#[derive(Debug)]
struct P256Signer(Arc<p256::ecdsa::SigningKey>);

impl Signer for P256Signer {
    fn sign(&self, message: &[u8]) -> Result<Vec<u8>, Error> {
        use p256::ecdsa::signature::Signer as _;
        let sig: p256::ecdsa::Signature =
            self.0.try_sign(message).map_err(|_| Error::General("ECDSA P-256 signing failed".into()))?;
        Ok(sig.to_der().as_bytes().to_vec())
    }

    fn scheme(&self) -> SignatureScheme {
        SignatureScheme::ECDSA_NISTP256_SHA256
    }
}

#![forbid(unsafe_code)]
//! SAL's `rustls` [`CryptoProvider`]: TLS 1.3 only, `libcrux` / `RustCrypto` primitives, and the
//! `stdlib::http` key-exchange policies.
//!
//! * Cipher suites (preference order): `TLS13_AES_256_GCM_SHA384`,
//!   `TLS13_CHACHA20_POLY1305_SHA256`, `TLS13_AES_128_GCM_SHA256`.
//! * [`TlsPolicy::PostQuantumStrict`]: key exchange `[X25519MLKEM768]` only. A classical-only
//!   peer cannot complete a handshake, and [`tls_enforce_policy`] re-checks the negotiated
//!   group afterwards anyway.
//! * [`TlsPolicy::HybridPreferred`]: `[X25519MLKEM768, X25519]`.
//! * [`TlsPolicy::ClassicalOnly`] (FFI code `2`, servers only): `[X25519]`, for interop tests.
//!
//! Clients verify the server against a caller-supplied CA PEM bundle or, when that is empty, the
//! operating system's roots (`rustls-native-certs`, loaded once per process).

use crate::handles;
use super::{tls_aead, tls_hash, tls_kx, tls_sign, tls_verify};
use crate::handles::{ERR_INVALID_ARG, ERR_POLICY};
use rustls::crypto::tls13::HkdfUsingHmac;
use rustls::crypto::{CipherSuiteCommon, CryptoProvider, GetRandomFailed, SecureRandom, SupportedKxGroup};
use rustls::pki_types::CertificateDer;
use rustls::{
    AlertDescription, CipherSuite, ClientConfig, Error, NamedGroup, PeerIncompatible, RootCertStore, ServerConfig,
    SupportedCipherSuite, Tls13CipherSuite,
};
use std::sync::{Arc, OnceLock};

/// AES-GCM records per key before rekeying (RFC 8446 section 5.5 / `rustls` defaults).
const GCM_CONFIDENTIALITY_LIMIT: u64 = 1 << 24;

static HKDF_SHA256: HkdfUsingHmac<'static> = HkdfUsingHmac(&tls_hash::HMAC_SHA256);
static HKDF_SHA384: HkdfUsingHmac<'static> = HkdfUsingHmac(&tls_hash::HMAC_SHA384);

/// `TLS13_AES_256_GCM_SHA384`.
pub static TLS13_AES_256_GCM_SHA384: Tls13CipherSuite = Tls13CipherSuite {
    common: CipherSuiteCommon {
        suite: CipherSuite::TLS13_AES_256_GCM_SHA384,
        hash_provider: &tls_hash::SHA384,
        confidentiality_limit: GCM_CONFIDENTIALITY_LIMIT,
    },
    hkdf_provider: &HKDF_SHA384,
    aead_alg: &tls_aead::AES_256_GCM,
    quic: None,
};

/// `TLS13_CHACHA20_POLY1305_SHA256`.
pub static TLS13_CHACHA20_POLY1305_SHA256: Tls13CipherSuite = Tls13CipherSuite {
    common: CipherSuiteCommon {
        suite: CipherSuite::TLS13_CHACHA20_POLY1305_SHA256,
        hash_provider: &tls_hash::SHA256,
        confidentiality_limit: u64::MAX,
    },
    hkdf_provider: &HKDF_SHA256,
    aead_alg: &tls_aead::CHACHA20_POLY1305,
    quic: None,
};

/// `TLS13_AES_128_GCM_SHA256`.
pub static TLS13_AES_128_GCM_SHA256: Tls13CipherSuite = Tls13CipherSuite {
    common: CipherSuiteCommon {
        suite: CipherSuite::TLS13_AES_128_GCM_SHA256,
        hash_provider: &tls_hash::SHA256,
        confidentiality_limit: GCM_CONFIDENTIALITY_LIMIT,
    },
    hkdf_provider: &HKDF_SHA256,
    aead_alg: &tls_aead::AES_128_GCM,
    quic: None,
};

/// The operating-system CSPRNG (`getrandom`).
#[derive(Debug)]
pub struct SalRandom;

static SAL_RANDOM: SalRandom = SalRandom;

impl SecureRandom for SalRandom {
    fn fill(&self, buf: &mut [u8]) -> Result<(), GetRandomFailed> {
        crate::crypto::provider::CryptoProvider::fill_random(crate::crypto::provider::provider(), buf).map_err(|_| GetRandomFailed)
    }
}

/// Which key-exchange groups a connection may use.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlsPolicy {
    /// `X25519MLKEM768` only (FFI code `0`, the default).
    PostQuantumStrict,
    /// `X25519MLKEM768`, then `X25519` (FFI code `1`).
    HybridPreferred,
    /// `X25519` only (FFI code `2`; servers only, for interoperability tests).
    ClassicalOnly,
}

impl TlsPolicy {
    /// The policy for FFI code `code` (`allow_classical`: whether code `2` is accepted).
    #[must_use]
    pub fn from_code(code: i64, allow_classical: bool) -> Option<Self> {
        match code {
            0 => Some(Self::PostQuantumStrict),
            1 => Some(Self::HybridPreferred),
            2 if allow_classical => Some(Self::ClassicalOnly),
            _ => None,
        }
    }

    /// The key-exchange groups, in preference order.
    #[must_use]
    pub fn kx_groups(self) -> Vec<&'static dyn SupportedKxGroup> {
        match self {
            Self::PostQuantumStrict => vec![tls_kx::X25519MLKEM768],
            Self::HybridPreferred => vec![tls_kx::X25519MLKEM768, tls_kx::X25519],
            Self::ClassicalOnly => vec![tls_kx::X25519],
        }
    }
}

// @sace-calls kx_groups
/// SAL's crypto provider for `policy`.
#[must_use]
pub fn sal_crypto_provider(policy: TlsPolicy) -> CryptoProvider {
    CryptoProvider {
        cipher_suites: vec![
            SupportedCipherSuite::Tls13(&TLS13_AES_256_GCM_SHA384),
            SupportedCipherSuite::Tls13(&TLS13_CHACHA20_POLY1305_SHA256),
            SupportedCipherSuite::Tls13(&TLS13_AES_128_GCM_SHA256),
        ],
        kx_groups: policy.kx_groups(),
        signature_verification_algorithms: tls_verify::SUPPORTED_ALGORITHMS,
        secure_random: &SAL_RANDOM,
        key_provider: &tls_sign::KEY_PROVIDER,
    }
}

/// Every certificate in a PEM bundle; `ERR_INVALID_ARG` for a malformed or empty bundle.
fn tls_pem_certs(pem: &str) -> Result<Vec<CertificateDer<'static>>, i32> {
    let certs = rustls_pemfile::certs(&mut pem.as_bytes()).collect::<Result<Vec<_>, _>>().map_err(|_| ERR_INVALID_ARG)?;
    if certs.is_empty() { Err(ERR_INVALID_ARG) } else { Ok(certs) }
}

/// The operating system's trust anchors, loaded once; unusable certificates are skipped.
fn tls_native_roots() -> Arc<RootCertStore> {
    static ROOTS: OnceLock<Arc<RootCertStore>> = OnceLock::new();
    Arc::clone(ROOTS.get_or_init(|| {
        let mut store = RootCertStore::empty();
        let _ = store.add_parsable_certificates(rustls_native_certs::load_native_certs().certs);
        Arc::new(store)
    }))
}

// @sace-calls tls_pem_certs
// @sace-calls tls_native_roots
/// The client trust anchors: `custom_ca_pem` if it holds any text, else the system roots.
fn tls_roots(custom_ca_pem: &str) -> Result<Arc<RootCertStore>, i32> {
    if custom_ca_pem.trim().is_empty() {
        let roots = tls_native_roots();
        return if roots.is_empty() { Err(handles::ERR_HTTP_TLS) } else { Ok(roots) };
    }
    let mut store = RootCertStore::empty();
    for cert in tls_pem_certs(custom_ca_pem)? {
        store.add(cert).map_err(|_| ERR_INVALID_ARG)?;
    }
    Ok(Arc::new(store))
}

// @sace-calls sal_crypto_provider
// @sace-calls tls_roots
/// A TLS 1.3-only client configuration for `policy`.
///
/// # Errors
/// `ERR_INVALID_ARG` for a malformed CA bundle, `ERR_HTTP_TLS` without usable roots.
pub fn tls_client_config(policy: TlsPolicy, custom_ca_pem: &str) -> Result<Arc<ClientConfig>, i32> {
    let roots = tls_roots(custom_ca_pem)?;
    let config = ClientConfig::builder_with_provider(Arc::new(sal_crypto_provider(policy)))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|_| handles::ERR_HTTP_TLS)?
        .with_root_certificates(roots)
        .with_no_client_auth();
    Ok(Arc::new(config))
}

// @sace-calls sal_crypto_provider
// @sace-calls tls_pem_certs
/// A TLS 1.3-only server configuration for `policy` serving the PEM chain `cert_pem` (leaf
/// first) with the PEM private key `key_pem`.
///
/// # Errors
/// `ERR_INVALID_ARG` for malformed PEM, an unsupported key, or a key that does not match the
/// leaf certificate.
pub fn tls_server_config(policy: TlsPolicy, cert_pem: &str, key_pem: &str) -> Result<Arc<ServerConfig>, i32> {
    let certs = tls_pem_certs(cert_pem)?;
    let key = rustls_pemfile::private_key(&mut key_pem.as_bytes()).map_err(|_| ERR_INVALID_ARG)?.ok_or(ERR_INVALID_ARG)?;
    let config = ServerConfig::builder_with_provider(Arc::new(sal_crypto_provider(policy)))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .map_err(|_| handles::ERR_HTTP_TLS)?
        .with_no_client_auth()
        .with_single_cert(certs, key)
        .map_err(|_| ERR_INVALID_ARG)?;
    Ok(Arc::new(config))
}

/// `ERR_POLICY` unless the negotiated `group` is allowed: `PostQuantumStrict` requires
/// `X25519MLKEM768`, the other policies accept any group their provider offered.
///
/// # Errors
/// `ERR_POLICY` on a policy violation.
pub fn tls_enforce_policy(policy: TlsPolicy, group: Option<NamedGroup>) -> Result<(), i32> {
    match (policy, group) {
        (TlsPolicy::PostQuantumStrict, Some(NamedGroup::X25519MLKEM768)) | (TlsPolicy::HybridPreferred | TlsPolicy::ClassicalOnly, Some(_)) => Ok(()),
        _ => Err(ERR_POLICY),
    }
}

/// The status of a failed handshake: `ERR_POLICY` when a `PostQuantumStrict` endpoint found
/// no common key-exchange group (or the peer said so with a `handshake_failure` alert),
/// otherwise `ERR_HTTP_TLS`.
#[must_use]
pub fn tls_error_status(policy: TlsPolicy, err: &Error) -> i32 {
    let no_common_group = matches!(
        err,
        Error::PeerIncompatible(PeerIncompatible::NoKxGroupsInCommon) | Error::AlertReceived(AlertDescription::HandshakeFailure)
    );
    if policy == TlsPolicy::PostQuantumStrict && no_common_group { ERR_POLICY } else { handles::ERR_HTTP_TLS }
}

/// The IANA name of a key-exchange group (`"X25519MLKEM768"`, `"X25519"`, ...).
#[must_use]
pub fn tls_group_name(group: NamedGroup) -> String {
    match group {
        NamedGroup::X25519MLKEM768 => "X25519MLKEM768".to_owned(),
        NamedGroup::X25519 => "X25519".to_owned(),
        other => format!("{other:?}"),
    }
}

/// The IANA name of a cipher suite (`"TLS13_AES_256_GCM_SHA384"`, ...).
#[must_use]
pub fn tls_suite_name(suite: CipherSuite) -> String {
    format!("{suite:?}")
}

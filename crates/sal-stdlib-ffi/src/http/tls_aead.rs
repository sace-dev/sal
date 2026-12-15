#![forbid(unsafe_code)]
//! TLS 1.3 record protection (RFC 8446 section 5.2): AES-128-GCM / AES-256-GCM and
//! ChaCha20-Poly1305 routed through the detached AEAD primitives of [`crate::crypto::provider`].

use crate::crypto::provider;
use crate::crypto::provider::{aead_gcm_open, aead_gcm_seal, chacha_open_detached, chacha_seal_detached};
use aes_gcm::aead::KeyInit;
use aes_gcm::{Aes128Gcm, Aes256Gcm};
use rustls::crypto::cipher::{
    AeadKey, InboundOpaqueMessage, InboundPlainMessage, Iv, MessageDecrypter, MessageEncrypter, Nonce as TlsNonce,
    OutboundOpaqueMessage, OutboundPlainMessage, PrefixedPayload, Tls13AeadAlgorithm, UnsupportedOperationError,
    make_tls13_aad,
};
use rustls::{ConnectionTrafficSecrets, ContentType, Error, ProtocolVersion};
use zeroize::Zeroize;

/// AES-128-GCM for `TLS13_AES_128_GCM_SHA256`.
pub static AES_128_GCM: TlsAead = TlsAead::Aes128;

/// AES-256-GCM for `TLS13_AES_256_GCM_SHA384`.
pub static AES_256_GCM: TlsAead = TlsAead::Aes256;

/// ChaCha20-Poly1305 for `TLS13_CHACHA20_POLY1305_SHA256`.
pub static CHACHA20_POLY1305: TlsAead = TlsAead::ChaCha;

/// One TLS 1.3 AEAD algorithm.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlsAead {
    /// AES-128-GCM.
    Aes128,
    /// AES-256-GCM.
    Aes256,
    /// ChaCha20-Poly1305.
    ChaCha,
}

/// An AEAD seal or open failure (bad key, bad tag or cipher error); carries no detail.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AeadFailure;

/// A keyed record cipher.
pub enum TlsCipher {
    /// AES-128-GCM.
    Aes128(Box<Aes128Gcm>),
    /// AES-256-GCM.
    Aes256(Box<Aes256Gcm>),
    /// ChaCha20-Poly1305 with its raw key (zeroized on drop).
    ChaCha([u8; 32]),
    /// A key of the wrong length: every operation fails.
    Broken,
}

impl Drop for TlsCipher {
    fn drop(&mut self) {
        if let Self::ChaCha(key) = self {
            key.zeroize();
        }
    }
}

impl TlsCipher {
    /// A cipher for `alg` keyed with `key` ([`TlsCipher::Broken`] on a bad key length).
    #[must_use]
    pub fn new(alg: TlsAead, key: &[u8]) -> Self {
        match alg {
            TlsAead::Aes128 => Aes128Gcm::new_from_slice(key).map_or(Self::Broken, |c| Self::Aes128(Box::new(c))),
            TlsAead::Aes256 => Aes256Gcm::new_from_slice(key).map_or(Self::Broken, |c| Self::Aes256(Box::new(c))),
            TlsAead::ChaCha => <[u8; 32]>::try_from(key).map_or(Self::Broken, Self::ChaCha),
        }
    }

    // @sace-calls aead_gcm_seal
    // @sace-calls chacha_seal_detached
    /// Encrypts `buf` in place and returns the detached tag.
    ///
    /// # Errors
    /// [`AeadFailure`] for a broken key or a cipher failure.
    pub fn seal(&self, nonce: &[u8; 12], aad: &[u8], buf: &mut [u8]) -> Result<[u8; provider::TAG_LEN], AeadFailure> {
        let sealed = match self {
            Self::Aes128(c) => aead_gcm_seal(c.as_ref(), nonce, aad, buf),
            Self::Aes256(c) => aead_gcm_seal(c.as_ref(), nonce, aad, buf),
            Self::ChaCha(key) => chacha_seal_detached(key, nonce, aad, buf),
            Self::Broken => Err(0),
        };
        sealed.map_err(|_| AeadFailure)
    }

    // @sace-calls aead_gcm_open
    // @sace-calls chacha_open_detached
    /// Decrypts `buf` in place after checking the detached `tag`.
    ///
    /// # Errors
    /// [`AeadFailure`] if authentication fails.
    pub fn open(&self, nonce: &[u8; 12], aad: &[u8], buf: &mut [u8], tag: &[u8]) -> Result<(), AeadFailure> {
        let opened = match self {
            Self::Aes128(c) => aead_gcm_open(c.as_ref(), nonce, aad, buf, tag),
            Self::Aes256(c) => aead_gcm_open(c.as_ref(), nonce, aad, buf, tag),
            Self::ChaCha(key) => chacha_open_detached(key, nonce, aad, buf, tag),
            Self::Broken => Err(0),
        };
        opened.map_err(|_| AeadFailure)
    }
}

impl Tls13AeadAlgorithm for TlsAead {
    // @sace-calls new
    fn encrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageEncrypter> {
        Box::new(RecordCipher { cipher: TlsCipher::new(*self, key.as_ref()), iv })
    }

    fn decrypter(&self, key: AeadKey, iv: Iv) -> Box<dyn MessageDecrypter> {
        Box::new(RecordCipher { cipher: TlsCipher::new(*self, key.as_ref()), iv })
    }

    fn key_len(&self) -> usize {
        match self {
            Self::Aes128 => 16,
            Self::Aes256 | Self::ChaCha => 32,
        }
    }

    fn extract_keys(&self, key: AeadKey, iv: Iv) -> Result<ConnectionTrafficSecrets, UnsupportedOperationError> {
        Ok(match self {
            Self::Aes128 => ConnectionTrafficSecrets::Aes128Gcm { key, iv },
            Self::Aes256 => ConnectionTrafficSecrets::Aes256Gcm { key, iv },
            Self::ChaCha => ConnectionTrafficSecrets::Chacha20Poly1305 { key, iv },
        })
    }
}

/// One direction of a TLS 1.3 record layer.
struct RecordCipher {
    cipher: TlsCipher,
    iv: Iv,
}

impl MessageEncrypter for RecordCipher {
    // @sace-calls seal
    fn encrypt(&mut self, msg: OutboundPlainMessage<'_>, seq: u64) -> Result<OutboundOpaqueMessage, Error> {
        let total_len = self.encrypted_payload_len(msg.payload.len());
        let mut payload = PrefixedPayload::with_capacity(total_len);
        payload.extend_from_chunks(&msg.payload);
        payload.extend_from_slice(&[u8::from(msg.typ)]);
        let nonce = TlsNonce::new(&self.iv, seq).0;
        let aad = make_tls13_aad(total_len);
        let tag = self.cipher.seal(&nonce, &aad, payload.as_mut()).map_err(|AeadFailure| Error::EncryptError)?;
        payload.extend_from_slice(&tag);
        Ok(OutboundOpaqueMessage::new(ContentType::ApplicationData, ProtocolVersion::TLSv1_2, payload))
    }

    fn encrypted_payload_len(&self, payload_len: usize) -> usize {
        payload_len + 1 + provider::TAG_LEN
    }
}

impl MessageDecrypter for RecordCipher {
    // @sace-calls open
    fn decrypt<'a>(&mut self, mut msg: InboundOpaqueMessage<'a>, seq: u64) -> Result<InboundPlainMessage<'a>, Error> {
        let payload = &mut msg.payload;
        let Some(plain_len) = payload.len().checked_sub(provider::TAG_LEN) else { return Err(Error::DecryptError) };
        let nonce = TlsNonce::new(&self.iv, seq).0;
        let aad = make_tls13_aad(payload.len());
        let (body, tag) = payload.split_at_mut(plain_len);
        self.cipher.open(&nonce, &aad, body, tag).map_err(|AeadFailure| Error::DecryptError)?;
        payload.truncate(plain_len);
        msg.into_tls13_unpadded_message()
    }
}

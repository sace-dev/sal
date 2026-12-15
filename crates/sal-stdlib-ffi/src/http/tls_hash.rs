#![forbid(unsafe_code)]
//! SHA-256 / SHA-384 hashing and HMAC for the TLS 1.3 key schedule.
//!
//! `rustls` derives every traffic secret through `HkdfUsingHmac` over [`HMAC_SHA256`] /
//! [`HMAC_SHA384`], so this file is the whole HKDF (RFC 5869) of SAL's provider. HMAC is the
//! RFC 2104 construction over `sha2` with the inner and outer pads absorbed once per key, which
//! keeps keying infallible (no `Result` to unwrap) and lets every tag clone two hash states.
//! Key pads are zeroized as soon as they are absorbed.

use rustls::crypto::hash::{Context, Hash, HashAlgorithm, Output};
use rustls::crypto::hmac::{Hmac, Key, Tag};
use sha2::{Digest, Sha256, Sha384};
use std::marker::PhantomData;
use zeroize::Zeroize;

/// SHA-256 for `TLS13_AES_128_GCM_SHA256` and `TLS13_CHACHA20_POLY1305_SHA256`.
pub static SHA256: ShaHash<Sha256> = ShaHash { algorithm: HashAlgorithm::SHA256, digest: PhantomData };

/// SHA-384 for `TLS13_AES_256_GCM_SHA384`.
pub static SHA384: ShaHash<Sha384> = ShaHash { algorithm: HashAlgorithm::SHA384, digest: PhantomData };

/// HMAC-SHA256 (block size 64).
pub static HMAC_SHA256: ShaHmac<Sha256> = ShaHmac { block_len: 64, digest: PhantomData };

/// HMAC-SHA384 (block size 128).
pub static HMAC_SHA384: ShaHmac<Sha384> = ShaHmac { block_len: 128, digest: PhantomData };

/// A `sha2` hash function as a `rustls` [`Hash`].
pub struct ShaHash<D> {
    algorithm: HashAlgorithm,
    digest: PhantomData<fn() -> D>,
}

impl<D: Digest + Clone + Send + Sync + 'static> Hash for ShaHash<D> {
    fn start(&self) -> Box<dyn Context> {
        Box::new(ShaContext(D::new()))
    }

    fn hash(&self, data: &[u8]) -> Output {
        Output::new(D::digest(data).as_slice())
    }

    fn output_len(&self) -> usize {
        <D as Digest>::output_size()
    }

    fn algorithm(&self) -> HashAlgorithm {
        self.algorithm
    }
}

/// A running hash.
struct ShaContext<D>(D);

impl<D: Digest + Clone + Send + Sync + 'static> Context for ShaContext<D> {
    fn fork_finish(&self) -> Output {
        Output::new(self.0.clone().finalize().as_slice())
    }

    fn fork(&self) -> Box<dyn Context> {
        Box::new(ShaContext(self.0.clone()))
    }

    fn finish(self: Box<Self>) -> Output {
        Output::new(self.0.finalize().as_slice())
    }

    fn update(&mut self, data: &[u8]) {
        Digest::update(&mut self.0, data);
    }
}

/// HMAC over a `sha2` hash with block length `block_len`.
pub struct ShaHmac<D> {
    block_len: usize,
    digest: PhantomData<fn() -> D>,
}

/// The RFC 2104 pad of `key` XOR `pad`, `block_len` bytes long (keys longer than a block are
/// hashed first).
fn hmac_pad<D: Digest>(key: &[u8], block_len: usize, pad: u8) -> Vec<u8> {
    let mut block = if key.len() > block_len { D::digest(key).as_slice().to_vec() } else { key.to_vec() };
    block.resize(block_len, 0);
    for byte in &mut block {
        *byte ^= pad;
    }
    block
}

impl<D: Digest + Clone + Send + Sync + 'static> Hmac for ShaHmac<D> {
    // @sace-calls hmac_pad
    fn with_key(&self, key: &[u8]) -> Box<dyn Key> {
        let mut inner_pad = hmac_pad::<D>(key, self.block_len, 0x36);
        let mut outer_pad = hmac_pad::<D>(key, self.block_len, 0x5c);
        let mut inner = D::new();
        Digest::update(&mut inner, &inner_pad);
        let mut outer = D::new();
        Digest::update(&mut outer, &outer_pad);
        inner_pad.zeroize();
        outer_pad.zeroize();
        Box::new(ShaHmacKey { inner, outer })
    }

    fn hash_output_len(&self) -> usize {
        <D as Digest>::output_size()
    }
}

/// An HMAC key as its two pre-keyed hash states.
struct ShaHmacKey<D> {
    inner: D,
    outer: D,
}

impl<D: Digest + Clone + Send + Sync + 'static> Key for ShaHmacKey<D> {
    fn sign_concat(&self, first: &[u8], middle: &[&[u8]], last: &[u8]) -> Tag {
        let mut inner = self.inner.clone();
        Digest::update(&mut inner, first);
        for part in middle {
            Digest::update(&mut inner, part);
        }
        Digest::update(&mut inner, last);
        let mut outer = self.outer.clone();
        Digest::update(&mut outer, inner.finalize().as_slice());
        Tag::new(outer.finalize().as_slice())
    }

    fn tag_len(&self) -> usize {
        <D as Digest>::output_size()
    }
}

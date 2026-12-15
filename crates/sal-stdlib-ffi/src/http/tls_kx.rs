#![forbid(unsafe_code)]
//! TLS 1.3 key exchange groups routed through [`crate::crypto::provider`]: the post-quantum
//! hybrid `X25519MLKEM768` (`draft-ietf-tls-ecdhe-mlkem`, code point `0x11EC`) and classical
//! `X25519`.
//!
//! Unlike standalone `stdlib::crypto::KemAlg::X25519MlKem768` (which applies HKDF-SHA256),
//! TLS 1.3 feeds the raw 64-byte concatenation `mlkem_ss || x25519_ss` into its key schedule.
//! All underlying ML-KEM-768, X25519 (with constant-time all-zero rejection) and CSPRNG
//! primitives go through [`crate::crypto::provider::provider`]; every private seed and
//! intermediate secret lives in `Zeroizing` memory.

use crate::crypto::Kem;
use crate::crypto::pq::{MLKEM_SEED_LEN, MLKEM_SS_LEN};
use crate::crypto::pq;
use crate::crypto::provider::{CryptoProvider, provider};
use rustls::crypto::{ActiveKeyExchange, CompletedKeyExchange, SharedSecret, SupportedKxGroup};
use rustls::{Error, NamedGroup, PeerMisbehaved, ProtocolVersion};
use zeroize::{Zeroize, Zeroizing};

/// `X25519MLKEM768` client key share length (1216).
pub const HYBRID_CLIENT_SHARE_LEN: usize = pq::MLKEM768_EK_LEN + pq::X25519_LEN;

/// `X25519MLKEM768` server key share length (1120).
pub const HYBRID_SERVER_SHARE_LEN: usize = pq::MLKEM768_CT_LEN + pq::X25519_LEN;

/// `X25519MLKEM768` shared secret length (64).
pub const HYBRID_SECRET_LEN: usize = MLKEM_SS_LEN + pq::X25519_LEN;

/// The post-quantum hybrid group, offered first (and alone under `PostQuantumStrict`).
pub static X25519MLKEM768: &dyn SupportedKxGroup = &X25519MlKem768Group;

/// The classical group, only for `HybridPreferred` fallback and classical-only test servers.
pub static X25519: &dyn SupportedKxGroup = &X25519Group;

/// A malformed peer key share.
fn kx_invalid_share() -> Error {
    Error::PeerMisbehaved(PeerMisbehaved::InvalidKeyShare)
}

/// `N` secret bytes from [`CryptoProvider::fill_random`], zeroized on drop.
fn kx_random<const N: usize>() -> Result<Zeroizing<[u8; N]>, Error> {
    let mut buf = Zeroizing::new([0_u8; N]);
    provider().fill_random(buf.as_mut()).map_err(|_| Error::FailedToGetRandomBytes)?;
    Ok(buf)
}

// @sace-calls kx_random
/// A fresh X25519 key pair: the zeroizing private scalar and its public key.
fn kx_x25519_pair() -> Result<(Zeroizing<[u8; pq::X25519_LEN]>, [u8; pq::X25519_LEN]), Error> {
    let secret = kx_random::<{ pq::X25519_LEN }>()?;
    let public = provider().x25519_public(secret.as_slice()).map_err(|_| Error::General("x25519 key generation failed".into()))?;
    Ok((secret, public))
}

// @sace-calls kx_invalid_share
/// The X25519 shared secret via [`CryptoProvider::x25519_shared`] (rejects low-order points).
fn kx_x25519_shared(secret: &[u8; pq::X25519_LEN], peer: &[u8]) -> Result<Zeroizing<[u8; pq::X25519_LEN]>, Error> {
    provider().x25519_shared(secret, peer).map_err(|_| kx_invalid_share())
}

/// `pq || classical` (64 bytes, RFC draft TLS layout) as a [`SharedSecret`].
fn kx_hybrid_secret(pq: &[u8], classical: &[u8; pq::X25519_LEN]) -> Result<SharedSecret, Error> {
    if pq.len() != MLKEM_SS_LEN {
        return Err(Error::General("unexpected ML-KEM shared secret length".into()));
    }
    let mut both = [0_u8; HYBRID_SECRET_LEN];
    let (head, tail) = both.split_at_mut(MLKEM_SS_LEN);
    head.copy_from_slice(pq);
    tail.copy_from_slice(classical);
    let secret = SharedSecret::from(&both[..]);
    both.zeroize();
    Ok(secret)
}

/// Classical X25519 (RFC 7748 / RFC 8446).
#[derive(Debug)]
pub struct X25519Group;

impl SupportedKxGroup for X25519Group {
    // @sace-calls kx_x25519_pair
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let (secret, public) = kx_x25519_pair()?;
        Ok(Box::new(ActiveX25519 { secret, public }))
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

/// A started X25519 exchange.
struct ActiveX25519 {
    secret: Zeroizing<[u8; pq::X25519_LEN]>,
    public: [u8; pq::X25519_LEN],
}

impl ActiveKeyExchange for ActiveX25519 {
    // @sace-calls kx_x25519_shared
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<SharedSecret, Error> {
        let shared = kx_x25519_shared(&self.secret, peer_pub_key)?;
        Ok(SharedSecret::from(shared.as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.public
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::X25519
    }
}

/// The `X25519MLKEM768` hybrid group.
#[derive(Debug)]
pub struct X25519MlKem768Group;

impl SupportedKxGroup for X25519MlKem768Group {
    // @sace-calls kx_random
    // @sace-calls kx_x25519_pair
    fn start(&self) -> Result<Box<dyn ActiveKeyExchange>, Error> {
        let mlkem_seed = kx_random::<MLKEM_SEED_LEN>()?;
        let mlkem_pk = provider()
            .kem_public_key(Kem::MlKem768, mlkem_seed.as_slice())
            .map_err(|_| Error::General("ml-kem-768 key generation failed".into()))?;
        let (x25519, x25519_public) = kx_x25519_pair()?;
        let mut share = Vec::with_capacity(HYBRID_CLIENT_SHARE_LEN);
        share.extend_from_slice(&mlkem_pk);
        share.extend_from_slice(&x25519_public);
        Ok(Box::new(ActiveHybrid { mlkem_seed, x25519, share }))
    }

    // @sace-calls kx_invalid_share
    // @sace-calls kx_random
    // @sace-calls kx_x25519_pair
    // @sace-calls kx_x25519_shared
    // @sace-calls kx_hybrid_secret
    fn start_and_complete(&self, client_share: &[u8]) -> Result<CompletedKeyExchange, Error> {
        if client_share.len() != HYBRID_CLIENT_SHARE_LEN {
            return Err(kx_invalid_share());
        }
        let (ek, x25519_peer) = client_share.split_at(pq::MLKEM768_EK_LEN);
        let coins = kx_random::<MLKEM_SS_LEN>()?;
        let (ciphertext, pq_secret) =
            provider().kem_encapsulate(Kem::MlKem768, ek, coins.as_slice()).map_err(|_| kx_invalid_share())?;
        let (x25519, x25519_public) = kx_x25519_pair()?;
        let classical = kx_x25519_shared(&x25519, x25519_peer)?;
        let mut pub_key = Vec::with_capacity(HYBRID_SERVER_SHARE_LEN);
        pub_key.extend_from_slice(&ciphertext);
        pub_key.extend_from_slice(&x25519_public);
        let secret = kx_hybrid_secret(&pq_secret, &classical)?;
        Ok(CompletedKeyExchange { group: NamedGroup::X25519MLKEM768, pub_key, secret })
    }

    fn name(&self) -> NamedGroup {
        NamedGroup::X25519MLKEM768
    }

    fn usable_for_version(&self, version: ProtocolVersion) -> bool {
        version == ProtocolVersion::TLSv1_3
    }
}

/// A started `X25519MLKEM768` exchange (client side); both seeds zeroize on drop.
struct ActiveHybrid {
    mlkem_seed: Zeroizing<[u8; MLKEM_SEED_LEN]>,
    x25519: Zeroizing<[u8; pq::X25519_LEN]>,
    share: Vec<u8>,
}

impl ActiveKeyExchange for ActiveHybrid {
    // @sace-calls kx_invalid_share
    // @sace-calls kx_x25519_shared
    // @sace-calls kx_hybrid_secret
    fn complete(self: Box<Self>, peer_pub_key: &[u8]) -> Result<SharedSecret, Error> {
        if peer_pub_key.len() != HYBRID_SERVER_SHARE_LEN {
            return Err(kx_invalid_share());
        }
        let (ciphertext, x25519_peer) = peer_pub_key.split_at(pq::MLKEM768_CT_LEN);
        let classical = kx_x25519_shared(&self.x25519, x25519_peer)?;
        let pq_secret =
            provider().kem_decapsulate(Kem::MlKem768, self.mlkem_seed.as_slice(), ciphertext).map_err(|_| kx_invalid_share())?;
        kx_hybrid_secret(&pq_secret, &classical)
    }

    fn hybrid_component(&self) -> Option<(NamedGroup, &[u8])> {
        Some((NamedGroup::X25519, self.share.get(pq::MLKEM768_EK_LEN..)?))
    }

    // @sace-calls kx_x25519_shared
    fn complete_hybrid_component(self: Box<Self>, peer_pub_key: &[u8]) -> Result<SharedSecret, Error> {
        let shared = kx_x25519_shared(&self.x25519, peer_pub_key)?;
        Ok(SharedSecret::from(shared.as_slice()))
    }

    fn pub_key(&self) -> &[u8] {
        &self.share
    }

    fn group(&self) -> NamedGroup {
        NamedGroup::X25519MLKEM768
    }
}

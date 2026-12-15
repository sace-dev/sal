//! `stdlib::crypto` key rings: versioned AEAD keys behind the linear SAL `must record KeyRing`.
//!
//! A ring holds keys `1, 2, …` (never reused), each `Active`, `Retired` or `Revoked`; at most one
//! is active. Every transition runs under the [`RINGS`] table lock, so concurrent callers see the
//! old or the new active key, never a mix; new key material is drawn *before* taking the lock.
//!
//! * `rotate`: the active key (if any) becomes `Retired`, a fresh key `max + 1` becomes `Active`.
//! * `retire`: an `Active` / `Retired` key becomes `Retired`: it still opens old envelopes but
//!   never seals again (retiring the active key leaves the ring without one until `rotate`).
//! * `revoke`: the key bytes are zeroized and the key is `Revoked`: it neither seals nor opens
//!   (`ERR_POLICY`, fail closed).
//!
//! `seal` consumes its nonce handle first, binds `(version, algId, keyId, context)` as canonical
//! AAD ([`super::envelope::sealed_aad`]) and returns the envelope wire form; `open` rebuilds the
//! AAD from the envelope fields and the caller's context.

use super::envelope::{SealedParts, check_version, encode_sealed, sealed_aad};
use super::prim::{random_vec, take_nonce};
use super::provider::{CryptoProvider, KEY_LEN, NONCE_LEN, provider};
use super::{Aead, ENVELOPE_VERSION, ERR_NO_KEY, ERR_POLICY, Policy, Res, bytes_arg};
use crate::ffi_helpers;
use crate::handles::{ERR_INVALID_HANDLE, ERR_LIMIT, HandleTable};
use std::collections::BTreeMap;
use zeroize::{Zeroize, Zeroizing};

/// The lifecycle state of one ring key.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KeyStatus {
    /// Seals and opens.
    Active,
    /// Opens only.
    Retired,
    /// Neither; the key bytes are gone.
    Revoked,
}

impl KeyStatus {
    /// The stable code (`0` active, `1` retired, `2` revoked).
    #[must_use]
    pub fn status_code(self) -> i64 {
        match self {
            Self::Active => 0,
            Self::Retired => 1,
            Self::Revoked => 2,
        }
    }
}

/// One versioned key.
struct RingKey {
    status: KeyStatus,
    key: Zeroizing<Vec<u8>>,
}

/// A key ring: its policy, AEAD algorithm and keys by id.
pub struct KeyRingState {
    policy: Policy,
    aead: Aead,
    keys: BTreeMap<u64, RingKey>,
    active: Option<u64>,
}

/// Every open key ring.
static RINGS: HandleTable<KeyRingState> = HandleTable::new();

// @sace-calls len
/// The number of open key rings.
pub(crate) fn ring_count() -> i64 {
    i64::try_from(RINGS.len()).unwrap_or(i64::MAX)
}

impl KeyRingState {
    /// A ring whose key `1` is `first` (active).
    #[must_use]
    pub fn new(policy: Policy, aead: Aead, first: Zeroizing<Vec<u8>>) -> Self {
        let mut keys = BTreeMap::new();
        keys.insert(1, RingKey { status: KeyStatus::Active, key: first });
        Self { policy, aead, keys, active: Some(1) }
    }

    /// The ring's policy.
    #[must_use]
    pub fn policy(&self) -> Policy {
        self.policy
    }

    /// The id of the active key.
    ///
    /// # Errors
    ///
    /// [`ERR_NO_KEY`] when no key is active.
    pub fn active_id(&self) -> Res<u64> {
        self.active.ok_or(ERR_NO_KEY)
    }

    /// The status of key `id`, if the ring ever had it.
    #[must_use]
    pub fn status_of(&self, id: u64) -> Option<KeyStatus> {
        self.keys.get(&id).map(|k| k.status)
    }

    /// Atomically retires the active key and activates `key` as `max id + 1`.
    ///
    /// # Errors
    ///
    /// `ERR_LIMIT` once key ids are exhausted.
    pub fn rotate(&mut self, key: Zeroizing<Vec<u8>>) -> Res<u64> {
        let id = self.keys.keys().next_back().copied().unwrap_or(0).checked_add(1).ok_or(ERR_LIMIT)?;
        if let Some(old) = self.active.and_then(|a| self.keys.get_mut(&a)) {
            old.status = KeyStatus::Retired;
        }
        self.keys.insert(id, RingKey { status: KeyStatus::Active, key });
        self.active = Some(id);
        Ok(id)
    }

    /// Retires key `id` (open-only from now on).
    ///
    /// # Errors
    ///
    /// [`ERR_NO_KEY`] for an unknown id, [`ERR_POLICY`] for a revoked key.
    pub fn retire(&mut self, id: u64) -> Res<()> {
        let entry = self.keys.get_mut(&id).ok_or(ERR_NO_KEY)?;
        if entry.status == KeyStatus::Revoked {
            return Err(ERR_POLICY);
        }
        entry.status = KeyStatus::Retired;
        if self.active == Some(id) {
            self.active = None;
        }
        Ok(())
    }

    /// Revokes key `id`: zeroizes its bytes; it neither seals nor opens again. Idempotent.
    ///
    /// # Errors
    ///
    /// [`ERR_NO_KEY`] for an unknown id.
    pub fn revoke(&mut self, id: u64) -> Res<()> {
        let entry = self.keys.get_mut(&id).ok_or(ERR_NO_KEY)?;
        entry.key.zeroize();
        entry.status = KeyStatus::Revoked;
        if self.active == Some(id) {
            self.active = None;
        }
        Ok(())
    }

    // @sace-calls active_id
    // @sace-calls sealed_aad
    // @sace-calls encode_sealed
    // @sace-calls aead_seal
    /// Seals `plaintext` under the active key and `nonce`; returns the wire form.
    ///
    /// # Errors
    ///
    /// [`ERR_NO_KEY`] without an active key, provider errors otherwise.
    pub fn seal_active(&self, nonce: [u8; NONCE_LEN], plaintext: &[u8], context: &[u8]) -> Res<Vec<u8>> {
        let key_id = self.active_id()?;
        let entry = self.keys.get(&key_id).ok_or(ERR_NO_KEY)?;
        let alg_id = u32::try_from(self.aead.alg_id()).map_err(|_| ERR_POLICY)?;
        let aad = sealed_aad(ENVELOPE_VERSION, alg_id, key_id, context);
        let ciphertext = provider().aead_seal(self.aead, &entry.key, &nonce, &aad, plaintext)?;
        Ok(encode_sealed(&SealedParts { version: ENVELOPE_VERSION, alg_id, key_id, nonce, ciphertext }))
    }

    // @sace-calls check_version
    // @sace-calls sealed_aad
    // @sace-calls aead_open
    /// Opens an envelope sealed by this ring. Fails closed: an unknown version or algorithm and a
    /// revoked key are [`ERR_POLICY`], an unknown key id [`ERR_NO_KEY`], tampering `ERR_CRYPTO`.
    ///
    /// # Errors
    ///
    /// See above.
    pub fn open_sealed(&self, parts: &SealedParts, context: &[u8]) -> Res<Zeroizing<Vec<u8>>> {
        check_version(parts.version)?;
        if i64::from(parts.alg_id) != self.aead.alg_id() {
            return Err(ERR_POLICY);
        }
        let entry = self.keys.get(&parts.key_id).ok_or(ERR_NO_KEY)?;
        if entry.status == KeyStatus::Revoked {
            return Err(ERR_POLICY);
        }
        let aad = sealed_aad(parts.version, parts.alg_id, parts.key_id, context);
        provider().aead_open(self.aead, &entry.key, &parts.nonce, &aad, &parts.ciphertext)
    }
}

// @sace-calls with_mut
/// Runs `f` on ring `ring` under the table lock.
fn with_ring<R>(ring: i64, f: impl FnOnce(&mut KeyRingState) -> Res<R>) -> Res<R> {
    RINGS.with_mut(ring, f).unwrap_or(Err(ERR_INVALID_HANDLE))
}

// @sace-calls random_vec
// @sace-calls new
// @sace-calls insert
// @sace-calls deliver_int
/// A new key ring (policy code `policy`, AEAD id `aead_alg`) with active key `1`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_new(policy: i64, aead_alg: i64, out: Option<&mut i64>) -> i32 {
    let res = Policy::from_code(policy).and_then(|policy| {
        let aead = Aead::from_id(aead_alg)?;
        let state = KeyRingState::new(policy, aead, random_vec(KEY_LEN)?);
        match RINGS.insert(state) {
            0 => Err(ERR_LIMIT),
            h => Ok(h),
        }
    });
    ffi_helpers::deliver_int(out, res)
}

// @sace-calls random_vec
// @sace-calls with_ring
// @sace-calls rotate
// @sace-calls deliver_int
/// Atomic rotation; the new active key id through `out`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_rotate(ring: i64, out: Option<&mut i64>) -> i32 {
    let res = random_vec(KEY_LEN).and_then(|key| with_ring(ring, |r| r.rotate(key))).and_then(|id| i64::try_from(id).map_err(|_| ERR_LIMIT));
    ffi_helpers::deliver_int(out, res)
}

// @sace-calls with_ring
// @sace-calls retire
// @sace-calls crypto_status
/// Retires key `key_id` of `ring`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_retire(ring: i64, key_id: u64) -> i32 {
    ffi_helpers::status(with_ring(ring, |r| r.retire(key_id)))
}

// @sace-calls with_ring
// @sace-calls revoke
// @sace-calls crypto_status
/// Revokes (and zeroizes) key `key_id` of `ring`.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_revoke(ring: i64, key_id: u64) -> i32 {
    ffi_helpers::status(with_ring(ring, |r| r.revoke(key_id)))
}

// @sace-calls with_ring
// @sace-calls active_id
// @sace-calls deliver_int
/// The active key id of `ring` through `out` (`ERR_NOT_FOUND` when none is active).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_active_id(ring: i64, out: Option<&mut i64>) -> i32 {
    ffi_helpers::deliver_int(out, with_ring(ring, |r| r.active_id()).and_then(|id| i64::try_from(id).map_err(|_| ERR_LIMIT)))
}

// @sace-calls with_ring
// @sace-calls status_of
// @sace-calls status_code
/// The status code of key `key_id` (`0` active, `1` retired, `2` revoked, `-1` unknown key or
/// ring).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_key_status(ring: i64, key_id: u64) -> i64 {
    with_ring(ring, |r| Ok(r.status_of(key_id).map_or(-1, KeyStatus::status_code))).unwrap_or(-1)
}

// @sace-calls take_nonce
// @sace-calls bytes_arg
// @sace-calls with_ring
// @sace-calls seal_active
// @sace-calls deliver_bytes
/// Seals `plaintext` / `context` under the active key of `ring`, consuming nonce `nonce` first;
/// returns the envelope wire form.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_seal(ring: i64, nonce: i64, plaintext: i64, context: i64, out: Option<&mut i64>) -> i32 {
    let nonce = take_nonce(nonce);
    let res = nonce.and_then(|nonce| {
        let (plaintext, context) = (bytes_arg(plaintext)?, bytes_arg(context)?);
        with_ring(ring, |r| r.seal_active(nonce, &plaintext, &context))
    });
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls bytes_arg
// @sace-calls with_ring
// @sace-calls open_sealed
// @sace-calls deliver_bytes
/// Opens the envelope `(version, alg_id, key_id, nonce, ciphertext)` for `context` with `ring`.
#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn sal_std_crypto_keyring_open(
    ring: i64,
    version: u32,
    alg_id: u32,
    key_id: u64,
    nonce: i64,
    ciphertext: i64,
    context: i64,
    out: Option<&mut i64>,
) -> i32 {
    let res = bytes_arg(nonce).and_then(|nonce| {
        let nonce = <[u8; NONCE_LEN]>::try_from(nonce.as_slice()).map_err(|_| super::ERR_CRYPTO)?;
        let parts = SealedParts { version, alg_id, key_id, nonce, ciphertext: bytes_arg(ciphertext)? };
        let context = bytes_arg(context)?;
        with_ring(ring, |r| r.open_sealed(&parts, &context)).map(|p| p.to_vec())
    });
    ffi_helpers::deliver_bytes(out, res)
}

// @sace-calls remove
/// Closes `ring`, zeroizing every key (`ERR_INVALID_HANDLE` if it is not open).
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_close(ring: i64) -> i32 {
    ffi_helpers::status(RINGS.remove(ring).map(drop).ok_or(ERR_INVALID_HANDLE))
}

// @sace-calls ring_count
/// The number of open key rings.
#[unsafe(no_mangle)]
pub extern "C" fn sal_std_crypto_keyring_open_count() -> i64 {
    ring_count()
}

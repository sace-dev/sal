#![forbid(unsafe_code)]
//! Canonical encodings bound by `SealedEnvelope` / `SignedEnvelope`.
//!
//! Every variable-length field is prefixed with its big-endian `u64` length and every encoding
//! starts with a length-prefixed domain label, so no two distinct inputs share an encoding and an
//! AAD can never be confused with a signing transcript:
//!
//! * sealed AAD: `label(SAL-SealedEnvelope-v1) || version:u32 || algId:u32 || keyId:u64 ||
//!   len(context) || context`
//! * signing transcript: `label(SAL-SignedEnvelope-v1) || version:u32 || algId:u32 || keyId:u64
//!   || len(context) || context || len(payload) || payload`, signed with FIPS 204 / 205 context
//!   string [`SIGNED_FIPS_CONTEXT`]
//! * sealed wire form: `version:u32 || algId:u32 || keyId:u64 || nonce[12] || ciphertext||tag`
//!   (all integers big-endian), decoded by SAL `stdlib::crypto::envelopeDecode`.

use super::provider::NONCE_LEN;
use super::{ENVELOPE_VERSION, ERR_POLICY, Res};
use crate::handles::ERR_INVALID_ARG;

/// Domain label of the sealed-envelope AAD.
pub const SEALED_LABEL: &[u8] = b"SAL-SealedEnvelope-v1";

/// Domain label of the signed-envelope transcript.
pub const SIGNED_LABEL: &[u8] = b"SAL-SignedEnvelope-v1";

/// FIPS 204 / 205 context string of every envelope signature.
pub const SIGNED_FIPS_CONTEXT: &[u8] = b"sal.stdlib.crypto.SignedEnvelope";

/// Length of the sealed wire header (`version`, `algId`, `keyId`, nonce).
pub const SEALED_HEADER_LEN: usize = 4 + 4 + 8 + NONCE_LEN;

/// A sealed envelope's fields.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SealedParts {
    pub version: u32,
    pub alg_id: u32,
    pub key_id: u64,
    pub nonce: [u8; NONCE_LEN],
    pub ciphertext: Vec<u8>,
}

/// Appends `field` with its big-endian `u64` length prefix.
fn push_field(out: &mut Vec<u8>, field: &[u8]) {
    out.extend_from_slice(&u64::try_from(field.len()).unwrap_or(u64::MAX).to_be_bytes());
    out.extend_from_slice(field);
}

// @sace-calls push_field
/// The common `label || version || algId || keyId || context` prefix.
fn header(label: &[u8], version: u32, alg_id: u32, key_id: u64, context: &[u8], extra: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(label.len() + context.len() + extra + 40);
    push_field(&mut out, label);
    out.extend_from_slice(&version.to_be_bytes());
    out.extend_from_slice(&alg_id.to_be_bytes());
    out.extend_from_slice(&key_id.to_be_bytes());
    push_field(&mut out, context);
    out
}

// @sace-calls header
/// The AAD a `SealedEnvelope` binds.
#[must_use]
pub fn sealed_aad(version: u32, alg_id: u32, key_id: u64, context: &[u8]) -> Vec<u8> {
    header(SEALED_LABEL, version, alg_id, key_id, context, 0)
}

// @sace-calls header
// @sace-calls push_field
/// The transcript a `SignedEnvelope` signs.
#[must_use]
pub fn signed_transcript(version: u32, alg_id: u32, key_id: u64, context: &[u8], payload: &[u8]) -> Vec<u8> {
    let mut out = header(SIGNED_LABEL, version, alg_id, key_id, context, payload.len() + 8);
    push_field(&mut out, payload);
    out
}

/// The envelope version check: only [`ENVELOPE_VERSION`] exists; anything else fails closed.
///
/// # Errors
///
/// [`ERR_POLICY`] for an unknown version.
pub fn check_version(version: u32) -> Res<()> {
    if version == ENVELOPE_VERSION { Ok(()) } else { Err(ERR_POLICY) }
}

/// The wire form of `parts`.
#[must_use]
pub fn encode_sealed(parts: &SealedParts) -> Vec<u8> {
    let mut out = Vec::with_capacity(SEALED_HEADER_LEN + parts.ciphertext.len());
    out.extend_from_slice(&parts.version.to_be_bytes());
    out.extend_from_slice(&parts.alg_id.to_be_bytes());
    out.extend_from_slice(&parts.key_id.to_be_bytes());
    out.extend_from_slice(&parts.nonce);
    out.extend_from_slice(&parts.ciphertext);
    out
}

/// Parses a wire-form envelope (the inverse of [`encode_sealed`]).
///
/// # Errors
///
/// `ERR_INVALID_ARG` for input shorter than the header.
pub fn decode_sealed(wire: &[u8]) -> Res<SealedParts> {
    if wire.len() < SEALED_HEADER_LEN {
        return Err(ERR_INVALID_ARG);
    }
    let (head, ciphertext) = wire.split_at(SEALED_HEADER_LEN);
    let word = |at: usize| u32::from_be_bytes([head[at], head[at + 1], head[at + 2], head[at + 3]]);
    let mut key = [0_u8; 8];
    key.copy_from_slice(&head[8..16]);
    let mut nonce = [0_u8; NONCE_LEN];
    nonce.copy_from_slice(&head[16..]);
    Ok(SealedParts { version: word(0), alg_id: word(4), key_id: u64::from_be_bytes(key), nonce, ciphertext: ciphertext.to_vec() })
}

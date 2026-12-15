//! SAL 1.1.5 Wave 3A: the `stdlib::crypto` C ABI against the real `sal-native` runtime. Covered
//! here: official SHA3 / SHAKE256 / BLAKE3 vectors, RFC 8439 and NIST GCM AEAD vectors with
//! tampered tag / AAD / nonce rejection, single-use nonces (raw FFI reuse fails), constant-time
//! compare, fail-closed unknown algorithm ids and the JIT registry. `crypto/asym.rs` covers
//! ML-KEM / X25519MLKEM768 and ML-DSA / SLH-DSA envelopes, `crypto/ring.rs` the `KeyRing`
//! lifecycle and the quarantined `compat` module, and `crypto/cli.rs` the SAL surface through the
//! real `sal` binary (`sal check` negatives, `sal test stdlib/crypto`).

mod common;

#[path = "crypto/asym.rs"]
mod asym;

#[path = "crypto/cli.rs"]
mod cli;

#[path = "crypto/ring.rs"]
mod ring;

use sal_stdlib_ffi::crypto::prim::{
    sal_std_crypto_aead_keygen, sal_std_crypto_aead_open, sal_std_crypto_aead_seal, sal_std_crypto_blake3, sal_std_crypto_blake3_keyed,
    sal_std_crypto_ct_eq, sal_std_crypto_nonce_discard, sal_std_crypto_nonce_new, sal_std_crypto_random_bytes, sal_std_crypto_secret_eq,
    sal_std_crypto_sha3_256, sal_std_crypto_sha3_512, sal_std_crypto_shake256,
};
use sal_stdlib_ffi::crypto::provider::{CryptoProvider, provider};
use sal_stdlib_ffi::crypto::{ALG_AES256_GCM, ALG_CHACHA20_POLY1305, Aead, ERR_CRYPTO, ERR_POLICY, sal_std_crypto_open_count};
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_INVALID_HANDLE, ERR_LIMIT, ERR_OK};
use sal_stdlib_ffi::rt_bridge::read_sal_bytes;
use sal_stdlib_ffi::stdlib_jit_symbols;
use std::collections::BTreeSet;
use std::sync::{Mutex, MutexGuard, PoisonError};

/// Serializes tests that create nonces or key rings, so `sal_std_crypto_open_count` is exact.
static TABLES: Mutex<()> = Mutex::new(());

/// The table lock (recovering from a poisoned lock after a failed test).
pub(crate) fn cr_lock() -> MutexGuard<'static, ()> {
    TABLES.lock().unwrap_or_else(PoisonError::into_inner)
}

// @sace-calls link_runtime
// @sace-calls make_sal_bytes
/// A fresh runtime `Bytes` handle holding `data`.
// @sace-calls sal_bytes
pub(crate) fn cr_bytes(data: &[u8]) -> i64 {
    common::sal_bytes(data)
}

// @sace-calls sal_secret
pub(crate) fn cr_secret(data: &[u8]) -> i64 {
    common::sal_secret(data)
}

// @sace-calls call_ok
pub(crate) fn cr_out(f: impl FnOnce(Option<&mut i64>) -> i32) -> Result<i64, i32> {
    common::call_ok(f)
}

pub(crate) fn cr_read(f: impl FnOnce(Option<&mut i64>) -> i32) -> Result<Vec<u8>, i32> {
    let h = cr_out(f)?;
    Ok(read_sal_bytes(h).expect("runtime bytes").to_vec())
}

// @sace-calls hex_decode
pub(crate) fn cr_hex(text: &str) -> Vec<u8> {
    common::hex_decode(text)
}

#[test]
fn sha3_and_shake256_match_fips_202_vectors() {
    let vectors = [
        (&b""[..], "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a", "a69f73cca23a9ac5c8b567dc185a756e97c982164fe25859e0d1dcc1475c80a615b2123af1f5f94c11e3e9402c3ac558f500199d95b6d3e301758586281dcd26", "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f"),
        (&b"abc"[..], "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532", "b751850b1a57168a5693cd924b6b096e08f621827444f70d884f5d0240d2712e10e116e9192af3c91a7ec57647e3934057340b4cf408d5a56592f8274eec53f0", "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739"),
    ];
    for (msg, s256, s512, shake) in vectors {
        assert_eq!(cr_read(|o| sal_std_crypto_sha3_256(cr_bytes(msg), o)), Ok(cr_hex(s256)), "{msg:?}");
        assert_eq!(cr_read(|o| sal_std_crypto_sha3_512(cr_bytes(msg), o)), Ok(cr_hex(s512)), "{msg:?}");
        assert_eq!(cr_read(|o| sal_std_crypto_shake256(cr_bytes(msg), 32, o)), Ok(cr_hex(shake)), "{msg:?}");
    }
    let long = cr_read(|o| sal_std_crypto_shake256(cr_bytes(b"abc"), 200, o)).expect("200-byte XOF");
    assert_eq!(long.len(), 200);
    assert_eq!(long[..32], cr_hex(vectors[1].3)[..], "XOF output is a prefix-extension");
    assert_eq!(cr_out(|o| sal_std_crypto_shake256(cr_bytes(b"x"), -1, o)), Err(ERR_INVALID_ARG));
    assert_eq!(cr_out(|o| sal_std_crypto_shake256(cr_bytes(b"x"), (1 << 20) + 1, o)), Err(ERR_LIMIT));
    assert_eq!(cr_out(|o| sal_std_crypto_sha3_256(0, o)), Err(ERR_INVALID_ARG), "invalid handle");
    assert_eq!(sal_std_crypto_sha3_256(cr_bytes(b"x"), None), ERR_INVALID_ARG, "null out");
}

// @sace-calls cr_read
// @sace-calls cr_secret
// @sace-calls sal_std_crypto_blake3
// @sace-calls sal_std_crypto_blake3_keyed
#[test]
fn blake3_matches_the_official_vectors() {
    assert_eq!(cr_read(|o| sal_std_crypto_blake3(cr_bytes(b""), o)), Ok(cr_hex("af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262")));
    assert_eq!(cr_read(|o| sal_std_crypto_blake3(cr_bytes(b"abc"), o)), Ok(cr_hex("6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85")));
    let key = cr_secret(b"whats the Elvish word for friend");
    assert_eq!(cr_read(|o| sal_std_crypto_blake3_keyed(key, cr_bytes(b""), o)), Ok(cr_hex("92b2b75604ed3c761f9d6f62392c8a9227ad0ea3f09573e783f1498a4ed60d26")));
    assert_eq!(cr_out(|o| sal_std_crypto_blake3_keyed(cr_secret(b"short"), cr_bytes(b""), o)), Err(sal_stdlib_ffi::crypto::ERR_INVALID_KEY));
}

// @sace-calls aead_seal
// @sace-calls aead_open
// @sace-calls provider
#[test]
fn aead_matches_rfc_8439_and_nist_gcm_vectors() {
    let key: Vec<u8> = (0x80_u8..=0x9f).collect();
    let nonce = cr_hex("070000004041424344454647");
    let aad = cr_hex("50515253c0c1c2c3c4c5c6c7");
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let sealed = provider().aead_seal(Aead::ChaCha20Poly1305, &key, &nonce, &aad, pt).expect("seal");
    let want = "d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc3ff4def08e4b7a9de576d26586cec64b61161ae10b594f09e26a7e902ecbd0600691";
    assert_eq!(sealed, cr_hex(want));
    assert_eq!(provider().aead_open(Aead::ChaCha20Poly1305, &key, &nonce, &aad, &sealed).map(|p| p.to_vec()), Ok(pt.to_vec()));
    let zero = [0_u8; 32];
    let iv = [0_u8; 12];
    assert_eq!(provider().aead_seal(Aead::Aes256Gcm, &zero, &iv, b"", b""), Ok(cr_hex("530f8afbc74536b9a963b4f1c4cb738b")));
    let block = provider().aead_seal(Aead::Aes256Gcm, &zero, &iv, b"", &[0_u8; 16]);
    assert_eq!(block, Ok(cr_hex("cea7403d4d606b6e074ec5d3baf39d18d0d1c8a799996bf0265b98b5d48ab919")));
    for alg in [Aead::ChaCha20Poly1305, Aead::Aes256Gcm] {
        let sealed = provider().aead_seal(alg, &key, &nonce, &aad, pt).expect("seal");
        let mut bad_tag = sealed.clone();
        if let Some(last) = bad_tag.last_mut() {
            *last ^= 1;
        }
        let mut bad_body = sealed.clone();
        bad_body[0] ^= 0x80;
        let mut bad_nonce = nonce.clone();
        bad_nonce[11] ^= 1;
        let mut bad_key = key.clone();
        bad_key[0] ^= 1;
        assert_eq!(provider().aead_open(alg, &key, &nonce, &aad, &bad_tag).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} tag");
        assert_eq!(provider().aead_open(alg, &key, &nonce, &aad, &bad_body).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} body");
        assert_eq!(provider().aead_open(alg, &key, &nonce, b"other aad", &sealed).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} aad");
        assert_eq!(provider().aead_open(alg, &key, &bad_nonce, &aad, &sealed).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} nonce");
        assert_eq!(provider().aead_open(alg, &bad_key, &nonce, &aad, &sealed).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} key");
        assert_eq!(provider().aead_open(alg, &key, &nonce, &aad, &sealed[..15]).map(|p| p.to_vec()), Err(ERR_CRYPTO), "{alg:?} short");
    }
}

// @sace-calls cr_lock
// @sace-calls sal_std_crypto_aead_keygen
// @sace-calls sal_std_crypto_nonce_new
// @sace-calls sal_std_crypto_aead_seal
// @sace-calls sal_std_crypto_aead_open
// @sace-calls sal_std_crypto_nonce_discard
// @sace-calls sal_std_crypto_open_count
#[test]
fn nonces_are_single_use_even_through_raw_ffi() {
    let _guard = cr_lock();
    for alg in [ALG_CHACHA20_POLY1305, ALG_AES256_GCM] {
        let key = cr_out(|o| sal_std_crypto_aead_keygen(alg, o)).expect("key");
        let nonce = cr_out(|o| sal_std_crypto_nonce_new(o)).expect("nonce");
        let pt = cr_bytes(b"attack at dawn");
        let aad = cr_bytes(b"header");
        let wire = cr_read(|o| sal_std_crypto_aead_seal(alg, key, nonce, pt, aad, o)).expect("seal");
        assert_eq!(wire.len(), 12 + 14 + 16);
        let (n, ct) = wire.split_at(12);
        assert_eq!(cr_read(|o| sal_std_crypto_aead_open(alg, key, cr_bytes(n), cr_bytes(ct), aad, o)), Ok(b"attack at dawn".to_vec()));
        assert_eq!(cr_out(|o| sal_std_crypto_aead_seal(alg, key, nonce, pt, aad, o)), Err(ERR_INVALID_HANDLE), "nonce reuse");
        assert_eq!(sal_std_crypto_nonce_discard(nonce), ERR_INVALID_HANDLE, "a used nonce cannot be discarded");
        let burned = cr_out(|o| sal_std_crypto_nonce_new(o)).expect("nonce");
        assert_eq!(cr_out(|o| sal_std_crypto_aead_seal(99, key, burned, pt, aad, o)), Err(ERR_POLICY), "unknown alg fails closed");
        assert_eq!(sal_std_crypto_nonce_discard(burned), ERR_INVALID_HANDLE, "a failed seal still burns its nonce");
        let unused = cr_out(|o| sal_std_crypto_nonce_new(o)).expect("nonce");
        assert_eq!(sal_std_crypto_nonce_discard(unused), ERR_OK);
        assert_eq!(sal_std_crypto_nonce_discard(unused), ERR_INVALID_HANDLE);
    }
    assert_eq!(cr_out(|o| sal_std_crypto_aead_keygen(0, o)), Err(ERR_POLICY));
    assert_eq!(sal_std_crypto_open_count(), 0, "no nonce or ring leaked");
}

// @sace-calls sal_std_crypto_random_bytes
// @sace-calls sal_std_crypto_ct_eq
// @sace-calls sal_std_crypto_secret_eq
#[test]
fn random_bytes_and_constant_time_compare() {
    let a = cr_read(|o| sal_std_crypto_random_bytes(64, o)).expect("random");
    let b = cr_read(|o| sal_std_crypto_random_bytes(64, o)).expect("random");
    assert_eq!(a.len(), 64);
    assert_ne!(a, b, "two CSPRNG draws differ");
    assert_eq!(cr_read(|o| sal_std_crypto_random_bytes(0, o)), Ok(Vec::new()));
    assert_eq!(cr_out(|o| sal_std_crypto_random_bytes(-5, o)), Err(ERR_INVALID_ARG));
    assert_eq!(cr_out(|o| sal_std_crypto_random_bytes((1 << 20) + 1, o)), Err(ERR_LIMIT));
    assert_eq!(sal_std_crypto_ct_eq(cr_bytes(b"same"), cr_bytes(b"same")), 1);
    assert_eq!(sal_std_crypto_ct_eq(cr_bytes(b"same"), cr_bytes(b"samf")), 0);
    assert_eq!(sal_std_crypto_ct_eq(cr_bytes(b"same"), cr_bytes(b"sam")), 0);
    assert_eq!(sal_std_crypto_ct_eq(cr_bytes(b""), cr_bytes(b"")), 1);
    assert_eq!(sal_std_crypto_ct_eq(0, cr_bytes(b"")), 0, "invalid handle is never equal");
    assert_eq!(sal_std_crypto_secret_eq(cr_secret(b"k"), cr_secret(b"k")), 1);
    assert_eq!(sal_std_crypto_secret_eq(cr_secret(b"k"), cr_secret(b"j")), 0);
}

// @sace-calls stdlib_jit_symbols
#[test]
fn every_crypto_export_is_registered_once() {
    let names: Vec<&str> = stdlib_jit_symbols().iter().map(|(name, _)| *name).collect();
    let unique: BTreeSet<&str> = names.iter().copied().collect();
    assert_eq!(unique.len(), names.len(), "duplicate JIT symbol");
    let ours: Vec<&str> = names.iter().copied().filter(|n| n.starts_with("sal_std_crypto_")).collect();
    assert_eq!(ours.len(), 46, "{ours:?}");
    let mut sorted = ours.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, ours, "crypto exports are registered in name order");
    for want in ["sal_std_crypto_keyring_seal", "sal_std_crypto_kem_decapsulate", "sal_std_crypto_compat_rsa_pss_verify", "sal_std_crypto_open_count"] {
        assert!(ours.contains(&want), "{want} missing");
    }
    assert!(stdlib_jit_symbols().iter().all(|(_, addr)| !addr.is_null()));
}

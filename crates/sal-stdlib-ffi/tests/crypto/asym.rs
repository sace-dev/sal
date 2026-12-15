//! ML-KEM-768 / ML-KEM-1024 / X25519MLKEM768 round trips with wrong-ciphertext, wrong-key and
//! malformed-key rejection, and ML-DSA-65 / ML-DSA-87 / SLH-DSA-SHA2-128s `SignedEnvelope`s with
//! tampered payload / context / key id / algorithm / version / signature rejection.

use super::{cr_bytes, cr_out, cr_read};
use sal_stdlib_ffi::crypto::asym::{
    sal_std_crypto_kem_coins, sal_std_crypto_kem_decapsulate, sal_std_crypto_kem_encap_ciphertext, sal_std_crypto_kem_encap_secret,
    sal_std_crypto_kem_keygen, sal_std_crypto_kem_public_key, sal_std_crypto_sig_keygen, sal_std_crypto_sig_public_key,
    sal_std_crypto_sign_envelope, sal_std_crypto_verify_envelope, sign_envelope, verify_envelope,
};
use sal_stdlib_ffi::crypto::envelope::signed_transcript;
use sal_stdlib_ffi::crypto::pq::{pq_kem_decapsulate, pq_kem_encapsulate, pq_kem_public};
use sal_stdlib_ffi::crypto::{
    ALG_ML_DSA_65, ALG_ML_DSA_87, ALG_ML_KEM_768, ALG_ML_KEM_1024, ALG_SLH_DSA_128S, ALG_X25519_ML_KEM_768, ERR_CRYPTO, ERR_INVALID_KEY,
    ERR_POLICY, Kem,
};
use sal_stdlib_ffi::handles::{ERR_INVALID_ARG, ERR_OK};
use sal_stdlib_ffi::rt_bridge::read_sal_bytes;

/// `(alg, public key, secret key, ciphertext, shared secret)` sizes of each KEM.
const KEMS: [(i64, usize, usize, usize); 3] = [(ALG_ML_KEM_768, 1184, 64, 1088), (ALG_ML_KEM_1024, 1568, 64, 1568), (ALG_X25519_ML_KEM_768, 1216, 96, 1120)];

// @sace-calls sal_std_crypto_kem_keygen
// @sace-calls sal_std_crypto_kem_public_key
// @sace-calls sal_std_crypto_kem_coins
// @sace-calls sal_std_crypto_kem_encap_ciphertext
// @sace-calls sal_std_crypto_kem_encap_secret
// @sace-calls sal_std_crypto_kem_decapsulate
#[test]
fn kem_round_trips_and_rejects_wrong_ciphertexts_and_keys() {
    for (alg, pk_len, sk_len, ct_len) in KEMS {
        let sk = cr_out(|o| sal_std_crypto_kem_keygen(alg, o)).expect("keygen");
        assert_eq!(read_sal_bytes(sk).map(|s| s.len()), Some(sk_len), "{alg}");
        let pk = cr_out(|o| sal_std_crypto_kem_public_key(alg, sk, o)).expect("public key");
        assert_eq!(read_sal_bytes(pk).map(|p| p.len()), Some(pk_len), "{alg}");
        let coins = cr_out(|o| sal_std_crypto_kem_coins(alg, o)).expect("coins");
        let ct = cr_read(|o| sal_std_crypto_kem_encap_ciphertext(alg, pk, coins, o)).expect("ciphertext");
        assert_eq!(ct.len(), ct_len, "{alg}");
        let sent = cr_read(|o| sal_std_crypto_kem_encap_secret(alg, pk, coins, o)).expect("shared secret");
        assert_eq!(sent.len(), 32);
        let got = cr_read(|o| sal_std_crypto_kem_decapsulate(alg, sk, cr_bytes(&ct), o)).expect("decapsulate");
        assert_eq!(got, sent, "{alg}: both sides agree");
        let mut bad_ct = ct.clone();
        bad_ct[0] ^= 1;
        let rejected = cr_read(|o| sal_std_crypto_kem_decapsulate(alg, sk, cr_bytes(&bad_ct), o));
        assert!(rejected.as_ref().map_or(true, |ss| *ss != sent), "{alg}: a tampered ciphertext never yields the secret");
        let other_sk = cr_out(|o| sal_std_crypto_kem_keygen(alg, o)).expect("keygen");
        let wrong = cr_read(|o| sal_std_crypto_kem_decapsulate(alg, other_sk, cr_bytes(&ct), o)).expect("implicit rejection");
        assert_ne!(wrong, sent, "{alg}: another key never yields the secret");
        let coins2 = cr_out(|o| sal_std_crypto_kem_coins(alg, o)).expect("coins");
        assert_ne!(cr_read(|o| sal_std_crypto_kem_encap_secret(alg, pk, coins2, o)), Ok(sent), "{alg}: fresh coins, fresh secret");
        let short_ct = cr_bytes(&ct[..ct.len() - 1]);
        assert_eq!(cr_out(|o| sal_std_crypto_kem_decapsulate(alg, sk, short_ct, o)), Err(ERR_INVALID_ARG), "{alg}");
        assert_eq!(cr_out(|o| sal_std_crypto_kem_encap_secret(alg, cr_bytes(&[7; 10]), coins, o)), Err(ERR_INVALID_KEY), "{alg}");
        assert_eq!(cr_out(|o| sal_std_crypto_kem_public_key(alg, super::cr_secret(&[1; 5]), o)), Err(ERR_INVALID_KEY), "{alg}");
    }
    assert_eq!(cr_out(|o| sal_std_crypto_kem_keygen(31, o)), Err(ERR_POLICY), "unknown KEM fails closed");
}

// @sace-calls pq_kem_public
// @sace-calls pq_kem_encapsulate
// @sace-calls pq_kem_decapsulate
#[test]
fn kems_are_deterministic_in_seed_and_coins_and_validate_public_keys() {
    for alg in [Kem::MlKem768, Kem::MlKem1024, Kem::X25519MlKem768] {
        let seed: Vec<u8> = (0..sal_stdlib_ffi::crypto::pq::kem_secret_len(alg)).map(|i| u8::try_from(i % 251).unwrap_or(0)).collect();
        let coins = vec![0x42_u8; sal_stdlib_ffi::crypto::pq::kem_coins_len(alg)];
        let pk = pq_kem_public(alg, &seed).expect("public");
        assert_eq!(pq_kem_public(alg, &seed), Ok(pk.clone()), "{alg:?}: a seed always gives the same key");
        let (ct, ss) = pq_kem_encapsulate(alg, &pk, &coins).expect("encapsulate");
        let (ct2, ss2) = pq_kem_encapsulate(alg, &pk, &coins).expect("encapsulate");
        assert_eq!((ct.clone(), ss.to_vec()), (ct2, ss2.to_vec()), "{alg:?}: same coins, same output");
        assert_eq!(pq_kem_decapsulate(alg, &seed, &ct).map(|s| s.to_vec()), Ok(ss.to_vec()));
        let mut bad_pk = pk.clone();
        bad_pk[..2].copy_from_slice(&[0xFF, 0xFF]);
        assert_eq!(pq_kem_encapsulate(alg, &bad_pk, &coins).map(|r| r.0), Err(ERR_INVALID_KEY), "{alg:?}: non-canonical key");
    }
    let mut hybrid_seed = vec![9_u8; 96];
    let pk = pq_kem_public(Kem::X25519MlKem768, &hybrid_seed).expect("public");
    let (ct, ss) = pq_kem_encapsulate(Kem::X25519MlKem768, &pk, &[3; 64]).expect("encapsulate");
    hybrid_seed[80] ^= 1;
    assert_ne!(pq_kem_decapsulate(Kem::X25519MlKem768, &hybrid_seed, &ct).map(|s| s.to_vec()), Ok(ss.to_vec()), "the X25519 half matters");
    let mut low_order = pk.clone();
    let n = low_order.len();
    low_order[n - 32..].fill(0);
    assert_eq!(pq_kem_encapsulate(Kem::X25519MlKem768, &low_order, &[3; 64]).map(|r| r.0), Err(ERR_CRYPTO), "all-zero X25519 point");
}

/// Signs `payload` / `context` with a fresh `alg` key; returns `(public key, secret handle, sig)`.
fn signed(alg: i64, key_id: u64, payload: &[u8], context: &[u8]) -> (Vec<u8>, i64, Vec<u8>) {
    let sk = cr_out(|o| sal_std_crypto_sig_keygen(alg, o)).expect("keygen");
    let pk = cr_read(|o| sal_std_crypto_sig_public_key(alg, sk, o)).expect("public key");
    let sig = cr_read(|o| sal_std_crypto_sign_envelope(alg, sk, key_id, cr_bytes(payload), cr_bytes(context), o)).expect("sign");
    (pk, sk, sig)
}

// @sace-calls signed
// @sace-calls sal_std_crypto_sig_keygen
// @sace-calls sal_std_crypto_sig_public_key
// @sace-calls sal_std_crypto_sign_envelope
// @sace-calls sal_std_crypto_verify_envelope
#[test]
fn signed_envelopes_verify_and_reject_every_tampering() {
    for (alg, pk_len, sig_len) in [(ALG_ML_DSA_65, 1952, 3309), (ALG_ML_DSA_87, 2592, 4627), (ALG_SLH_DSA_128S, 32, 7856)] {
        let algid = u32::try_from(alg).expect("alg id");
        let (pk, _, sig) = signed(alg, 7, b"release v42", b"sal.release");
        assert_eq!((pk.len(), sig.len()), (pk_len, sig_len), "{alg}");
        let verify = |pk: &[u8], version: u32, alg_id: u32, key_id: u64, payload: &[u8], context: &[u8], sig: &[u8]| {
            sal_std_crypto_verify_envelope(alg, cr_bytes(pk), version, alg_id, key_id, cr_bytes(payload), cr_bytes(context), cr_bytes(sig))
        };
        assert_eq!(verify(&pk, 1, algid, 7, b"release v42", b"sal.release", &sig), ERR_OK, "{alg}");
        assert_eq!(verify(&pk, 1, algid, 7, b"release v43", b"sal.release", &sig), ERR_CRYPTO, "{alg}: payload");
        assert_eq!(verify(&pk, 1, algid, 7, b"release v42", b"sal.debug", &sig), ERR_CRYPTO, "{alg}: context");
        assert_eq!(verify(&pk, 1, algid, 8, b"release v42", b"sal.release", &sig), ERR_CRYPTO, "{alg}: key id");
        let mut bad_sig = sig.clone();
        bad_sig[sig_len / 2] ^= 1;
        assert_eq!(verify(&pk, 1, algid, 7, b"release v42", b"sal.release", &bad_sig), ERR_CRYPTO, "{alg}: signature");
        assert_eq!(verify(&pk, 1, algid, 7, b"release v42", b"sal.release", &sig[1..]), ERR_CRYPTO, "{alg}: truncated");
        assert_eq!(verify(&pk, 2, algid, 7, b"release v42", b"sal.release", &sig), ERR_POLICY, "{alg}: unknown version");
        assert_eq!(verify(&pk, 1, algid + 1, 7, b"release v42", b"sal.release", &sig), ERR_POLICY, "{alg}: algorithm id");
        let (other_pk, _, _) = signed(alg, 7, b"x", b"y");
        assert_eq!(verify(&other_pk, 1, algid, 7, b"release v42", b"sal.release", &sig), ERR_CRYPTO, "{alg}: another key");
        assert_eq!(verify(&pk[1..], 1, algid, 7, b"release v42", b"sal.release", &sig), ERR_INVALID_KEY, "{alg}: malformed key");
    }
    assert_eq!(cr_out(|o| sal_std_crypto_sig_keygen(19, o)), Err(ERR_POLICY), "unknown signature algorithm fails closed");
}

// @sace-calls sign_envelope
// @sace-calls verify_envelope
// @sace-calls signed_transcript
#[test]
fn envelope_transcripts_are_domain_separated_and_unambiguous() {
    let a = signed_transcript(1, 16, 1, b"ab", b"c");
    let b = signed_transcript(1, 16, 1, b"a", b"bc");
    assert_ne!(a, b, "length prefixes keep context / payload boundaries");
    assert_ne!(signed_transcript(1, 16, 1, b"", b""), sal_stdlib_ffi::crypto::envelope::sealed_aad(1, 16, 1, b""), "labels separate domains");
    let seed = [5_u8; 32];
    let sk = sal_stdlib_ffi::crypto::pq::pq_sig_secret(sal_stdlib_ffi::crypto::Sig::MlDsa65, &seed).expect("secret");
    let pk = sal_stdlib_ffi::crypto::pq::pq_sig_public(sal_stdlib_ffi::crypto::Sig::MlDsa65, &sk).expect("public");
    let sig = sign_envelope(ALG_ML_DSA_65, &sk, 3, b"payload", b"ctx").expect("sign");
    assert_eq!(verify_envelope(ALG_ML_DSA_65, &pk, 1, 16, 3, b"payload", b"ctx", &sig), Ok(()));
    assert_eq!(verify_envelope(ALG_ML_DSA_87, &pk, 1, 16, 3, b"payload", b"ctx", &sig), Err(ERR_POLICY), "algorithm confusion");
    let raw = sal_stdlib_ffi::crypto::pq::pq_sign(sal_stdlib_ffi::crypto::Sig::MlDsa65, &sk, b"payload", b"", &[0; 32]).expect("raw");
    assert_eq!(verify_envelope(ALG_ML_DSA_65, &pk, 1, 16, 3, b"payload", b"ctx", &raw), Err(ERR_CRYPTO), "a raw signature is not an envelope");
}

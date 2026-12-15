//! SAL's `libcrux` / `RustCrypto` `CryptoProvider` below the HTTP layer: `X25519MLKEM768` and
//! `X25519` agreement and share validation, HMAC (RFC 4231) and AEAD (RFC 8439, NIST GCM)
//! vectors, and a full in-memory TLS 1.3 handshake plus multi-record traffic for every cipher
//! suite under every key-exchange policy.

use super::fixtures::{CA_ED25519_PEM, CA_RSA_PEM, LEAF_ED25519_KEY, LEAF_ED25519_PEM, LEAF_P256_KEY, LEAF_P256_PEM};
use rustls::crypto::CryptoProvider;
use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, NamedGroup, RootCertStore, ServerConfig, ServerConnection, SupportedCipherSuite};
use sal_stdlib_ffi::crypto::provider;
use sal_stdlib_ffi::http::tls_aead::{TlsAead, TlsCipher};
use sal_stdlib_ffi::http::tls_hash::{HMAC_SHA256, HMAC_SHA384};
use sal_stdlib_ffi::http::tls_kx::{HYBRID_CLIENT_SHARE_LEN, HYBRID_SECRET_LEN, HYBRID_SERVER_SHARE_LEN, X25519, X25519MLKEM768};
use sal_stdlib_ffi::http::tls_provider::{
    TLS13_AES_128_GCM_SHA256, TLS13_AES_256_GCM_SHA384, TLS13_CHACHA20_POLY1305_SHA256, TlsPolicy, sal_crypto_provider,
};
use std::io::{Read, Write};
use std::sync::Arc;

// @sace-calls hex_decode
fn hex(s: &str) -> Vec<u8> {
    super::common::hex_decode(s)
}

// @sace-calls hex
#[test]
fn hybrid_kx_agrees_and_has_the_ietf_layout() {
    let client = X25519MLKEM768.start().expect("client share");
    assert_eq!(client.group(), NamedGroup::X25519MLKEM768);
    assert_eq!(client.pub_key().len(), HYBRID_CLIENT_SHARE_LEN);
    let server = X25519MLKEM768.start_and_complete(client.pub_key()).expect("server encapsulates");
    assert_eq!(server.pub_key.len(), HYBRID_SERVER_SHARE_LEN);
    assert_eq!(server.secret.secret_bytes().len(), HYBRID_SECRET_LEN);
    let (_, classical) = client.hybrid_component().expect("x25519 half");
    assert_eq!(classical, &client.pub_key()[1184..]);
    let mut tampered = server.pub_key.clone();
    let agreed = client.complete(&server.pub_key).expect("client decapsulates");
    assert_eq!(agreed.secret_bytes(), server.secret.secret_bytes());

    let other = X25519MLKEM768.start().expect("second client");
    tampered[17] ^= 1;
    let rejected = other.complete(&tampered).expect("ML-KEM rejects implicitly");
    assert_ne!(rejected.secret_bytes(), server.secret.secret_bytes());
}

#[test]
fn kx_rejects_malformed_and_low_order_shares() {
    let client = X25519MLKEM768.start().expect("share");
    assert!(X25519MLKEM768.start_and_complete(&client.pub_key()[1..]).is_err(), "short client share");
    let mut bad_ek = client.pub_key().to_vec();
    bad_ek[..384].fill(0xFF);
    assert!(X25519MLKEM768.start_and_complete(&bad_ek).is_err(), "FIPS 203 modulus check");
    let mut zero_x = client.pub_key().to_vec();
    zero_x[1184..].fill(0);
    assert!(X25519MLKEM768.start_and_complete(&zero_x).is_err(), "all-zero X25519 point");
    assert!(client.complete(&[0_u8; 10]).is_err(), "short server share");

    let a = X25519.start().expect("x25519");
    let b = X25519.start_and_complete(a.pub_key()).expect("x25519 server");
    assert_eq!((a.pub_key().len(), b.pub_key.len()), (32, 32));
    assert_eq!(a.complete(&b.pub_key).expect("agree").secret_bytes(), b.secret.secret_bytes());
    assert!(X25519.start_and_complete(&[0_u8; 32]).is_err());
    assert!(X25519.start_and_complete(&[9_u8; 31]).is_err());
}

#[test]
fn hmac_matches_rfc4231() {
    use rustls::crypto::hmac::Hmac;
    let tag = |h: &dyn Hmac, key: &[u8], data: &[u8]| h.with_key(key).sign(&[data]).as_ref().to_vec();
    let data = b"what do ya want for nothing?";
    assert_eq!(tag(&HMAC_SHA256, b"Jefe", data), hex("5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"));
    assert_eq!(
        tag(&HMAC_SHA384, b"Jefe", data),
        hex("af45d2e376484031617f78d2b58a6b1b9c7ef464f5a01b47e42ec3736322445e8e2240ca5e69e2c78b3239ecfab21649")
    );
    let long_key = [0xaa_u8; 131];
    let data = b"Test Using Larger Than Block-Size Key - Hash Key First";
    assert_eq!(tag(&HMAC_SHA256, &long_key, data), hex("60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"));
    assert_eq!(
        tag(&HMAC_SHA384, &long_key, data),
        hex("4ece084485813e9088d2c63a041bc5b44f9ef1012a2b588f3cd11f05033ac4c60c2ef6ab4030fe8296248df163f44952")
    );
}

#[test]
fn aead_matches_vectors_and_rejects_tampering() {
    let key: Vec<u8> = (0x80..=0x9f).collect();
    let nonce: [u8; 12] = hex("070000004041424344454647").try_into().expect("nonce");
    let aad = hex("50515253c0c1c2c3c4c5c6c7");
    let plain = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let chacha = TlsCipher::new(TlsAead::ChaCha, &key);
    let mut buf = plain.to_vec();
    let tag = chacha.seal(&nonce, &aad, &mut buf).expect("seal");
    assert_eq!(tag.to_vec(), hex("1ae10b594f09e26a7e902ecbd0600691"), "RFC 8439 section 2.8.2");
    assert_eq!(&buf[..4], &hex("d31a8d34")[..]);
    let mut opened = buf.clone();
    assert!(chacha.open(&nonce, &aad, &mut opened, &tag).is_ok());
    assert_eq!(opened, plain);
    let mut bad = tag;
    bad[0] ^= 1;
    assert!(chacha.open(&nonce, &aad, &mut buf.clone(), &bad).is_err());

    let zero = [0_u8; 12];
    let aes128 = TlsCipher::new(TlsAead::Aes128, &[0_u8; 16]);
    assert_eq!(aes128.seal(&zero, b"", &mut []).expect("seal").to_vec(), hex("58e2fccefa7e3061367f1d57a4e7455a"));
    let mut block = [0_u8; 16];
    let tag = aes128.seal(&zero, b"", &mut block).expect("seal");
    assert_eq!((block.to_vec(), tag.to_vec()), (hex("0388dace60b6a392f328c2b971b2fe78"), hex("ab6e47d42cec13bdf53a67b21257bddf")));
    let aes256 = TlsCipher::new(TlsAead::Aes256, &[0_u8; 32]);
    assert_eq!(aes256.seal(&zero, b"", &mut []).expect("seal").to_vec(), hex("530f8afbc74536b9a963b4f1c4cb738b"));
    assert!(aes256.open(&zero, b"x", &mut [], &tag).is_err());
    assert!(TlsCipher::new(TlsAead::Aes256, &[0_u8; 16]).seal(&zero, b"", &mut []).is_err(), "wrong key length fails closed");
    assert_eq!(provider::TAG_LEN, 16);
}

/// Client and server configurations restricted to one cipher suite.
fn in_memory_configs(suite: SupportedCipherSuite, policy: TlsPolicy, p256: bool) -> (Arc<ClientConfig>, Arc<ServerConfig>) {
    let provider = |p: TlsPolicy| Arc::new(CryptoProvider { cipher_suites: vec![suite], ..sal_crypto_provider(p) });
    let (cert, key, ca) = if p256 { (LEAF_P256_PEM, LEAF_P256_KEY, CA_RSA_PEM) } else { (LEAF_ED25519_PEM, LEAF_ED25519_KEY, CA_ED25519_PEM) };
    let mut roots = RootCertStore::empty();
    for c in rustls_pemfile::certs(&mut ca.as_bytes()) {
        roots.add(c.expect("ca pem")).expect("ca");
    }
    let client_policy = if policy == TlsPolicy::ClassicalOnly { TlsPolicy::HybridPreferred } else { policy };
    let client = ClientConfig::builder_with_provider(provider(client_policy))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("tls13")
        .with_root_certificates(roots)
        .with_no_client_auth();
    let chain = rustls_pemfile::certs(&mut cert.as_bytes()).collect::<Result<Vec<_>, _>>().expect("chain");
    let key = rustls_pemfile::private_key(&mut key.as_bytes()).expect("key pem").expect("key");
    let server = ServerConfig::builder_with_provider(provider(policy))
        .with_protocol_versions(&[&rustls::version::TLS13])
        .expect("tls13")
        .with_no_client_auth()
        .with_single_cert(chain, key)
        .expect("server cert");
    (Arc::new(client), Arc::new(server))
}

/// Moves TLS records both ways until both sides are quiet.
fn pump(client: &mut ClientConnection, server: &mut ServerConnection) {
    for _ in 0..64 {
        let mut up = Vec::new();
        while client.wants_write() {
            client.write_tls(&mut up).expect("client write");
        }
        let mut rd = &up[..];
        while !rd.is_empty() {
            server.read_tls(&mut rd).expect("server read");
            server.process_new_packets().expect("server process");
        }
        let mut down = Vec::new();
        while server.wants_write() {
            server.write_tls(&mut down).expect("server write");
        }
        let mut rd = &down[..];
        while !rd.is_empty() {
            client.read_tls(&mut rd).expect("client read");
            client.process_new_packets().expect("client process");
        }
        if up.is_empty() && down.is_empty() {
            return;
        }
    }
}

// @sace-calls in_memory_configs
// @sace-calls pump
#[test]
fn every_suite_and_policy_completes_a_handshake_and_carries_data() {
    let suites = [
        SupportedCipherSuite::Tls13(&TLS13_AES_256_GCM_SHA384),
        SupportedCipherSuite::Tls13(&TLS13_CHACHA20_POLY1305_SHA256),
        SupportedCipherSuite::Tls13(&TLS13_AES_128_GCM_SHA256),
    ];
    let policies = [(TlsPolicy::PostQuantumStrict, NamedGroup::X25519MLKEM768), (TlsPolicy::HybridPreferred, NamedGroup::X25519MLKEM768), (TlsPolicy::ClassicalOnly, NamedGroup::X25519)];
    for (i, suite) in suites.into_iter().enumerate() {
        for (policy, group) in policies {
            let (client_cfg, server_cfg) = in_memory_configs(suite, policy, i == 1);
            let mut client = ClientConnection::new(client_cfg, ServerName::try_from("localhost").expect("name")).expect("client");
            let mut server = ServerConnection::new(server_cfg).expect("server");
            pump(&mut client, &mut server);
            assert!(!client.is_handshaking() && !server.is_handshaking(), "{suite:?} {policy:?}");
            assert_eq!(client.negotiated_cipher_suite().map(|s| s.suite()), Some(suite.suite()));
            assert_eq!(client.negotiated_key_exchange_group().map(rustls::crypto::SupportedKxGroup::name), Some(group));
            let big: Vec<u8> = (0..70_000_u32).map(|i| (i % 251) as u8).collect();
            let mut got = Vec::new();
            for part in big.chunks(20_000) {
                client.writer().write_all(part).expect("client data");
                pump(&mut client, &mut server);
                let mut chunk = vec![0_u8; part.len()];
                server.reader().read_exact(&mut chunk).expect("server reads every record");
                got.extend_from_slice(&chunk);
            }
            assert_eq!(got, big);
            server.writer().write_all(b"pong").expect("server data");
            pump(&mut client, &mut server);
            let mut pong = [0_u8; 4];
            client.reader().read_exact(&mut pong).expect("client reads");
            assert_eq!(&pong, b"pong");
        }
    }
}

// @sace-calls stdlib_root
#[test]
fn sal_http_tests_embed_exact_rust_pem_fixtures() {
    let sal_src = std::fs::read_to_string(super::common::stdlib_root().join("http/tests.sal")).expect("read stdlib/http/tests.sal");
    for (name, pem) in [
        ("CA_ED25519_PEM", CA_ED25519_PEM),
        ("LEAF_ED25519_PEM", LEAF_ED25519_PEM),
        ("LEAF_ED25519_KEY", LEAF_ED25519_KEY),
    ] {
        let escaped = pem.replace('\n', "\\n");
        assert!(sal_src.contains(&escaped), "stdlib/http/tests.sal drifted from tests/http/fixtures.rs::{name}");
    }
}

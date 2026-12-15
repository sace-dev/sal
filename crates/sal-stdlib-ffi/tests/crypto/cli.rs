//! The `stdlib/crypto` SAL surface end to end through the real `sal` binary (`$SAL_BIN`, else
//! `sal` next to this test's `deps` directory, which `cargo build -p sal-cli` produces): the
//! stored sources check and run through the JIT, `sal test --stdlib=... --filter crypto` passes,
//! and the checker rejects a dropped or twice-used `EphemeralNonce`, a dropped `KeyRing`, and a
//! `Secret<Bytes>` key flowing into `stdlib::log` or `stdlib::fs`. Without a built `sal` (or with
//! a stale one that predates the crypto exports) these tests print why and return early.

use super::common::{TempDir, run_sal, sal_bin};
use std::path::PathBuf;

const USE_RING: &str = "function newRing() returns stdlib::crypto::KeyRing effects [alloc]
do
  match stdlib::crypto::keyringNew(stdlib::crypto::PostQuantumStrict, stdlib::crypto::ChaCha20Poly1305)
    case Ok(ring)
      return ring
    case Err(_)
      return stdlib::crypto::KeyRing(handle: 0)
  end
end

function useRing() returns Int effects [alloc]
do
  var ring = newRing()
  let id = match stdlib::crypto::keyringActiveId(edit ring)
    case Ok(k)
      k as Int
    case Err(_)
      -1
  end
  let closed = stdlib::crypto::keyringClose(take ring)
  return id * 100 + stdlib::crypto::cryptoOpenCount()
end
";

// @sace-calls sal_bin
fn crypto_sal() -> Option<PathBuf> {
    sal_bin("crypto cli", Some(("useRing", USE_RING)))
}

// @sace-calls crypto_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn the_crypto_surface_checks_and_runs_through_the_jit() {
    let Some(bin) = crypto_sal() else { return };
    let (out, text) = run_sal(&bin, &["check"], None);
    assert!(out.status.success(), "stdlib/crypto must check:\n{text}");
    let (_d, app) = TempDir::with_app("ring", USE_RING);
    let (out, text) = run_sal(&bin, &["run", &app.to_string_lossy(), "useRing"], None);
    assert!(out.status.success() && text.contains("useRing([]) = 100"), "key 1 active, ring closed, nothing leaked:\n{text}");
}

const NONCE_DROPPED: &str = "function dropNonce() returns Int effects [alloc]
do
  match stdlib::crypto::nonceNew()
    case Ok(nonce)
      return 1
    case Err(_)
      return 0
  end
end
";

const NONCE_TWICE: &str = "function sealTwice(key: Secret<Bytes>, nonce: stdlib::crypto::EphemeralNonce) returns Int effects [alloc]
do
  let input = stdlib::crypto::AeadSealInput(algorithm: stdlib::crypto::ChaCha20Poly1305, plaintext: bytesNew(), associatedData: bytesNew())
  let first = stdlib::crypto::aeadSeal(key, take nonce, input)
  let second = stdlib::crypto::aeadSeal(key, take nonce, input)
  return 1
end
";

const RING_DROPPED: &str = "function dropRing() returns Int effects [alloc]
do
  match stdlib::crypto::keyringNew(stdlib::crypto::PostQuantumStrict, stdlib::crypto::Aes256Gcm)
    case Ok(ring)
      return 1
    case Err(_)
      return 0
  end
end
";

const KEY_TO_LOG: &str = "function leakKey(key: Secret<Bytes>) returns Unit effects [alloc, log]
do
  let fs: List<stdlib::log::LogField> = listNew()
  stdlib::log::info(stdlib::log::loggerNew(stdlib::log::Info, false), key, fs)
end
";

const KEY_TO_FS: &str = "function saveKey(key: Secret<Bytes>) returns Int effects [alloc, io]
do
  let r = stdlib::fs::writeFileAtomic(\"/tmp/sal_w3a_key.bin\", key)
  return 0
end
";

// @sace-calls crypto_sal
// @sace-calls with_app
// @sace-calls run_sal
#[test]
fn nonce_and_keyring_linearity_and_secret_flow_are_compile_time_errors() {
    let Some(bin) = crypto_sal() else { return };
    let cases = [
        ("nonce_drop", NONCE_DROPPED, "was not consumed"),
        ("nonce_twice", NONCE_TWICE, "use of moved value `nonce`"),
        ("ring_drop", RING_DROPPED, "was not consumed"),
        ("key_log", KEY_TO_LOG, "information-flow violation: cannot pass `Secret<Bytes>` into `stdlib::log::info`"),
        ("key_fs", KEY_TO_FS, "information-flow violation: cannot pass `Secret<Bytes>` into `stdlib::fs::writeFileAtomic`"),
    ];
    for (tag, src, want) in cases {
        let (_d, app) = TempDir::with_app(tag, src);
        let (out, text) = run_sal(&bin, &["check", &app.to_string_lossy()], None);
        assert!(!out.status.success(), "{tag} must be rejected:\n{text}");
        assert!(text.contains(want), "{tag}: expected `{want}` in:\n{text}");
    }
}

// @sace-calls crypto_sal
// @sace-calls run_sal
#[test]
fn sal_test_runs_the_stored_crypto_tests() {
    let Some(bin) = crypto_sal() else { return };
    let (out, text) = run_sal(&bin, &["test", "--filter", "crypto"], None);
    assert!(out.status.success(), "sal test stdlib/crypto:\n{text}");
    assert!(!text.contains("FAIL"), "{text}");
}

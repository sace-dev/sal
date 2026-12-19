//! Proof-cache keys and entries: keys move exactly when a verdict's inputs move, entries are
//! authenticated, and tampered or foreign entries are rejected (fail closed).

mod common;

use sal_mir::fir::FirModule;
use sal_prove::cache::hmac::{encode_hex, hmac_sha256};
use sal_prove::cache::{CacheLookup, FsProofCache, ProofCache, cache_keys, cache_lookup, cache_store, owner_keys};
use sal_prove::{ObligationVerdict, ProveInput, ProveOptions, TrustLevel, prove_module, prove_module_cached};

const BASE: &str = "function isSmall(x: Int32) returns Bool\n  return x < 1000 and x > -1000\nend\n\
function clampSmall(x: Int32) returns Int32\n  ensures isSmall(result)\n  if x > 999\n    return 999\n  end\n  if x < -999\n    return -999\n  end\n  return x\nend\n\
function twice(x: Int32) returns Int32\n  let y = clampSmall(x)\n  return y + y\nend\n\
function plain(x: Int16) returns Int32\n  return (x as Int32) + 1\nend\n";

#[test]
fn hmac_matches_rfc_4231() {
    assert_eq!(encode_hex(&hmac_sha256(&[0x0b; 20], b"Hi There")), "b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7");
    assert_eq!(encode_hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")), "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843");
    let long = hmac_sha256(&[0xaa; 131], b"Test Using Larger Than Block-Size Key - Hash Key First");
    assert_eq!(encode_hex(&long), "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54");
}

#[test]
fn keys_track_exactly_what_a_verdict_reads() {
    let base = common::fir_of(BASE);
    let key = |fir: &FirModule, f: &str| owner_keys(fir, f, "tier0").expect("owner");
    // A spec helper's body is read by every clause that calls it.
    let helper = common::fir_of(&BASE.replace("x < 1000 and x > -1000", "x < 2000 and x > -2000"));
    assert_ne!(key(&base, "clampSmall"), key(&helper, "clampSmall"), "changing a spec helper invalidates its callers");
    assert_eq!(key(&base, "plain"), key(&helper, "plain"), "unrelated functions keep their keys");
    // An opaque callee's body is not read by Tier 0 / SMT proofs of its callers, but is by
    // refutations and kernel proofs.
    let body = common::fir_of(&BASE.replace("    return 999\n", "    return 998\n"));
    assert_eq!(key(&base, "twice").shallow, key(&body, "twice").shallow, "callers depend on the callee's contract only");
    assert_ne!(key(&base, "twice").deep, key(&body, "twice").deep);
    assert_ne!(key(&base, "clampSmall"), key(&body, "clampSmall"));
    // The solver identity is part of the key.
    assert_ne!(owner_keys(&base, "plain", "tier0"), owner_keys(&base, "plain", "tier0+z3[4.13.4]"));
    assert_eq!(key(&base, "plain"), key(&common::fir_of(BASE), "plain"), "keys are deterministic");
}

#[test]
fn entries_round_trip_and_tampering_fails_closed() {
    let dir = common::scratch_dir("proof_cache");
    let fir = common::fir_of(BASE);
    let keys = cache_keys(&fir, "tier0");
    let cache = FsProofCache::new(&dir, Some([7; 32]));
    let first = prove_module(ProveInput { fir: &fir, skipped: &[], laws: &[] }, None, &ProveOptions::default());
    let written = cache_store(&cache, &keys, &first).expect("store");
    assert!(written > 0);
    let (known, notes) = cache_lookup(&cache, &keys);
    assert!(notes.is_empty(), "{notes:?}");
    assert_eq!(known.get("plain#s0"), Some(&ObligationVerdict::Proved(TrustLevel::Tier0)));
    let second = prove_module_cached(ProveInput { fir: &fir, skipped: &[], laws: &[] }, &known, None, &ProveOptions::default());
    assert!(second.results.iter().filter(|r| r.verdict.proved_at().is_some()).all(|r| r.cached), "{}", second.render_human());
    // Another user's key does not authenticate the entry.
    let foreign = FsProofCache::new(&dir, Some([8; 32]));
    assert!(matches!(foreign.load(&keys["plain"].shallow), CacheLookup::Rejected(why) if why.contains("MAC")));
    // An entry copied under another key is rejected even with a valid MAC.
    let path = cache.entry_path(&keys["plain"].shallow);
    let other = cache.entry_path(&keys["twice"].shallow);
    std::fs::create_dir_all(other.parent().expect("parent")).expect("dir");
    std::fs::copy(&path, &other).expect("copy");
    assert!(matches!(cache.load(&keys["twice"].shallow), CacheLookup::Rejected(why) if why.contains("another key")));
    // Flipping a verdict byte breaks the MAC.
    let text = std::fs::read_to_string(&path).expect("entry");
    std::fs::write(&path, text.replace("proved tier0", "proved kernel")).expect("tamper");
    let (known, notes) = cache_lookup(&cache, &keys);
    assert!(!known.contains_key("plain#s0") && notes.iter().any(|n| n.contains("plain")), "{notes:?}");
    // Unauthenticated caches never hit.
    let open = FsProofCache::new(&dir.join("open"), None);
    open.store(&keys["plain"].shallow, &[("plain#s0".into(), ObligationVerdict::Proved(TrustLevel::Tier0))]).expect("store");
    assert!(matches!(open.load(&keys["plain"].shallow), CacheLookup::Rejected(_)));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn moving_a_function_moves_its_site_spans_but_never_its_hash() {
    let spanned = |src: &str| {
        let module = sal_core::parse_module(src).expect("parse");
        let (spec, spans) = sal_mir::spec_spans::lower_module_to_spec_mir_spanned(&module, None).expect("spec");
        let mut fir = sal_mir::fir::lower_spec_to_fir(&spec).expect("fir");
        sal_mir::fir::site_spans::fir_attach_site_spans(&spec, &spans, &mut fir);
        fir
    };
    let base = spanned(BASE);
    let shifted = spanned(&BASE.replace("function twice", "\n\n\n\nfunction twice"));
    let (a, b) = (base.function("twice").expect("twice"), shifted.function("twice").expect("twice"));
    assert_eq!(sal_mir::facts::fir_fn_hash(&base, a), sal_mir::facts::fir_fn_hash(&shifted, b), "blank lines never change the FIR hash");
    assert_eq!(sal_mir::fir::print_fir_fn(&base, a), sal_mir::fir::print_fir_fn(&shifted, b));
    assert_eq!(owner_keys(&base, "twice", "tier0"), owner_keys(&shifted, "twice", "tier0"));
    assert_eq!(a.sites, b.sites, "site identity ignores spans");
    let plain = common::fir_of(BASE);
    assert_eq!(sal_mir::facts::fir_fn_hash(&plain, plain.function("twice").expect("twice")), sal_mir::facts::fir_fn_hash(&base, a), "spans never reach the hash");
    let line = |f: &sal_mir::fir::FirFn| f.sites.iter().find(|s| s.kind == sal_mir::fir::SiteKind::AddOverflow).and_then(|s| s.span).map(|s| s.line);
    let at = line(a).expect("the add site is located");
    assert_eq!(line(b), Some(at + 4), "the span moves with the function");
    assert!(BASE.lines().nth(usize::try_from(at).expect("line") - 1).is_some_and(|l| l.contains("y + y")), "line {at}");
    let ens = base.function("clampSmall").and_then(|f| f.sites.iter().find(|s| s.kind == sal_mir::fir::SiteKind::Ensures)).and_then(|s| s.span);
    assert_eq!(ens.map(|s| s.line), Some(5), "an ensures obligation is located at its clause");
}

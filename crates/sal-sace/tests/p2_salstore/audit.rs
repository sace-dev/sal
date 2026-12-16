//! Adversarial audit regression tests for `SalStore` v1, `.salstore` archives, and manifests
//! (C1, H2, H3, H4, M4, L2).

use super::{CTR_APP, ENTRY_ID, HELPER_ID, LEAF_ID, assert_index_exact, chain_store, fn_int};
use sace_model::{Container, ContainerId, DependencyEdge, EdgeKind, SymbolId, SymbolVersion};
use sal_core::TargetId;
use sal_sace::{
    ArtifactKind, CompiledBlob, EditBatch, MANIFEST_SCHEMA_VERSION, ManifestDep, PackageCertificate,
    SalStore, StoreError, WorkspaceManifest, parse_manifest_symbol, resolve_manifest_deps,
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Serialize, Deserialize)]
struct TestPayload {
    format: String,
    rev: u64,
    symbols: BTreeMap<SymbolId, SymbolVersion>,
    containers: BTreeMap<ContainerId, Container>,
    rev_log: BTreeMap<u64, BTreeSet<SymbolId>>,
    artifacts: BTreeMap<String, CompiledBlob>,
}

#[derive(Serialize, Deserialize)]
struct TestEnvelope {
    protocol_version: u32,
    payload_sha256: String,
    payload: TestPayload,
}

fn archive_payload_digest(compact_payload: &str) -> String {
    let mut h = <sha2::Sha256 as sha2::Digest>::new();
    sha2::Digest::update(&mut h, b"SALSTORE-V1\0");
    sha2::Digest::update(&mut h, compact_payload.as_bytes());
    sha2::Digest::finalize(h).iter().fold(String::new(), |mut acc, b| {
        use std::fmt::Write;
        let _ = write!(&mut acc, "{b:02x}");
        acc
    })
}

fn mutate_and_resign(archive: &str, f: impl FnOnce(&mut TestPayload)) -> String {
    let mut env: TestEnvelope = serde_json::from_str(archive).expect("decode test envelope");
    f(&mut env.payload);
    let compact = serde_json::to_string(&env.payload).expect("compact payload");
    env.payload_sha256 = archive_payload_digest(&compact);
    serde_json::to_string(&env).expect("re-encode envelope")
}

#[test]
fn c1_archive_rejects_unknown_fields_and_duplicate_map_keys() {
    let mut store = chain_store();
    let cert = PackageCertificate {
        content_key: "ck:item".to_string(),
        contract_hash: "abcd".to_string(),
        algorithm: "ML-DSA-65".to_string(),
        signer_key_id: "k1".to_string(),
        signature_hex: "0011".to_string(),
    };
    let blob = CompiledBlob::new("ck:item", ArtifactKind::WasmModule, "wasm", b"hi".to_vec())
        .with_certificate(cert);
    store.put_artifact(blob).expect("put artifact");
    store
        .apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x + 2")))
        .expect("rev 1");
    let archive = store.export_archive().expect("export");

    // Unknown field on ArchiveEnvelope, ArchivePayload, CompiledBlob, PackageCertificate
    for mutate in [
        |v: &mut Value| { v["smuggled"] = json!(1); },
        |v: &mut Value| { v["payload"]["smuggled"] = json!(1); },
        |v: &mut Value| { v["payload"]["artifacts"]["ck:item"]["smuggled"] = json!(1); },
        |v: &mut Value| { v["payload"]["artifacts"]["ck:item"]["certificate"]["smuggled"] = json!(1); },
    ] {
        let mut v: Value = serde_json::from_str(&archive).expect("parse");
        mutate(&mut v);
        let raw = serde_json::to_string(&v).expect("encode");
        assert!(matches!(SalStore::import_archive(&raw), Err(StoreError::ArchiveFormatError(_))));
    }

    // Duplicate keys in symbols, containers, rev_log, artifacts
    for (field, dup_body) in [
        ("symbols", r#""sal:value:a": {}, "sal:value:a": {}"#),
        ("containers", r#""ctr:a.sal": {}, "ctr:a.sal": {}"#),
        ("rev_log", r#""1": [], "1": []"#),
        ("artifacts", r#""ck:a": {}, "ck:a": {}"#),
    ] {
        let mut payload = r#"{"format":"salstore/1","rev":1,"symbols":{},"containers":{},"rev_log":{},"artifacts":{}}"#.to_string();
        payload = payload.replacen(&format!(r#""{field}":{{}}"#), &format!(r#""{field}":{{{dup_body}}}"#), 1);
        let digest = archive_payload_digest(&payload);
        let raw = format!(r#"{{"protocol_version":1,"payload_sha256":"{digest}","payload":{payload}}}"#);
        assert!(
            matches!(SalStore::import_archive(&raw), Err(StoreError::ArchiveFormatError(msg)) if msg.contains("duplicate") || msg.contains("missing field")),
            "duplicate key in `{field}` must fail closed"
        );
    }
}

#[test]
fn h2_archive_rejects_unknown_language_forged_refs_and_metadata_tampering() {
    let mut store = chain_store();
    store
        .apply_edit(EditBatch::new().with_upsert("sal:value:dead", CTR_APP, fn_int("dead", "x")))
        .expect("add dead");
    store.apply_edit(EditBatch::new().with_delete("sal:value:dead")).expect("tombstone dead");
    let archive = store.export_archive().expect("export");

    // Unknown language on live symbol and tombstoned symbol (with valid payload_sha256!)
    for sym in [LEAF_ID, "sal:value:dead"] {
        let raw = mutate_and_resign(&archive, |p| {
            p.symbols.get_mut(sym).expect("sym").language = "python".to_string();
        });
        assert!(matches!(SalStore::import_archive(&raw), Err(StoreError::ArchiveFormatError(_))));
    }

    // Tombstoned symbol_id mismatch
    let raw = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut("sal:value:dead").expect("dead").symbol_id = "sal:value:other".to_string();
    });
    assert!(matches!(SalStore::import_archive(&raw), Err(StoreError::SymbolIdMismatch { .. })));

    // Tampered metadata: kind, visibility, body_hash
    let raw_kind = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut(LEAF_ID).expect("leaf").kind = "type".to_string();
    });
    assert!(matches!(SalStore::import_archive(&raw_kind), Err(StoreError::ArchiveFormatError(_))));

    let raw_vis = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut(LEAF_ID).expect("leaf").visibility = "private".to_string();
    });
    assert!(matches!(SalStore::import_archive(&raw_vis), Err(StoreError::ArchiveFormatError(_))));

    let raw_hash = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut(LEAF_ID).expect("leaf").body_hash = "deadbeef".to_string();
    });
    assert!(matches!(SalStore::import_archive(&raw_hash), Err(StoreError::IntegrityMismatch { .. })));

    // Missing from container members
    let raw_ctr = mutate_and_resign(&archive, |p| {
        p.containers.get_mut(CTR_APP).expect("ctr").members.retain(|m| m != LEAF_ID);
    });
    assert!(matches!(SalStore::import_archive(&raw_ctr), Err(StoreError::ArchiveFormatError(_))));

    // Forged sv.refs (deleting real edge or injecting fake edge, with valid payload_sha256!)
    let raw_drop = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut(HELPER_ID).expect("helper").refs.clear();
    });
    assert!(matches!(SalStore::import_archive(&raw_drop), Err(StoreError::ArchiveFormatError(_))));

    let raw_inject = mutate_and_resign(&archive, |p| {
        p.symbols.get_mut(LEAF_ID).expect("leaf").refs.insert(DependencyEdge {
            to: ENTRY_ID.to_string(),
            kind: EdgeKind::Calls,
        });
    });
    assert!(matches!(SalStore::import_archive(&raw_inject), Err(StoreError::ArchiveFormatError(_))));
}

#[test]
fn h3_artifact_certificate_transplantation_empty_key_and_target_mismatch() {
    let mut store = chain_store();

    // Empty content_key rejected by put_artifact
    let empty_blob = CompiledBlob::new("   ", ArtifactKind::CompiledObject, "native", b"obj".to_vec());
    assert!(matches!(store.put_artifact(empty_blob), Err(StoreError::ArchiveFormatError(_))));

    // Transplanted certificate (cert.content_key != blob.content_key) rejected by put_artifact
    let bad_cert = PackageCertificate {
        content_key: "ck:other".to_string(),
        contract_hash: "h1".to_string(),
        algorithm: "ML-DSA-65".to_string(),
        signer_key_id: "k1".to_string(),
        signature_hex: "00".to_string(),
    };
    let bad_blob = CompiledBlob::new("ck:target", ArtifactKind::WasmModule, "wasm", b"wasm".to_vec())
        .with_certificate(bad_cert);
    assert!(matches!(store.put_artifact(bad_blob), Err(StoreError::IntegrityMismatch { .. })));

    // Transplanted certificate smuggled via archive rejected on import (with valid payload_sha256!)
    let valid_cert = PackageCertificate {
        content_key: "ck:ok".to_string(),
        contract_hash: "h1".to_string(),
        algorithm: "ML-DSA-65".to_string(),
        signer_key_id: "k1".to_string(),
        signature_hex: "00".to_string(),
    };
    let ok_blob = CompiledBlob::new("ck:ok", ArtifactKind::WasmModule, "wasm", b"wasm".to_vec())
        .with_certificate(valid_cert);
    store.put_artifact(ok_blob).expect("put valid");
    let archive = store.export_archive().expect("export");
    let raw = mutate_and_resign(&archive, |p| {
        p.artifacts.get_mut("ck:ok").expect("blob").certificate.as_mut().expect("cert").content_key =
            "ck:stolen".to_string();
    });
    assert!(matches!(SalStore::import_archive(&raw), Err(StoreError::IntegrityMismatch { .. })));

    // resolve_manifest_deps rejects artifact whose target is not in manifest.targets
    let st_blob = CompiledBlob::new("ck:plc", ArtifactKind::EmitSource, "st", b"plc".to_vec());
    store.put_artifact(st_blob).expect("put st blob");
    let mut deps = BTreeMap::new();
    deps.insert("acme.plc".to_string(), ManifestDep { content_key: "ck:plc".to_string(), contract_hash: None, signer_key_id: None });
    let manifest = WorkspaceManifest {
        schema_version: MANIFEST_SCHEMA_VERSION,
        package_name: "app".to_string(),
        targets: [TargetId::Native, TargetId::Wasm].into_iter().collect(),
        dependencies: deps,
        link_flags: Vec::new(),
        entry_symbols: [ENTRY_ID.to_string()].into_iter().collect(),
    };
    let err = resolve_manifest_deps(&manifest, &store).expect_err("target mismatch must fail");
    assert!(err.contains("target `st`"), "{err}");
}

#[test]
fn h4_apply_edit_index_exact_on_shadowing_container_move_and_contract_edits() {
    // 1. Shadowing: namespace app caller -> global helper; then insert app::helper
    let mut files = BTreeMap::new();
    files.insert("global.sal".to_string(), fn_int("helper", "x + 1"));
    files.insert(
        "app.sal".to_string(),
        "namespace app\n  public function caller(x: Int) returns Int\n    effects none\n  do\n    return helper(x)\n  end\nend\n".to_string(),
    );
    let mut store = SalStore::from_map(&files).expect("init");
    assert_eq!(store.get_callers(&"sal:value:helper".to_string()), vec!["sal:value:app::caller".to_string()]);
    assert_index_exact(&store);

    store
        .apply_edit(EditBatch::new().with_upsert(
            "sal:value:app::helper",
            "ctr:app.sal",
            "namespace app\n  public function helper(x: Int) returns Int\n    effects none\n  do\n    return x + 99\n  end\nend\n",
        ))
        .expect("shadow helper");
    assert!(store.get_callers(&"sal:value:helper".to_string()).is_empty());
    assert_eq!(store.get_callers(&"sal:value:app::helper".to_string()), vec!["sal:value:app::caller".to_string()]);
    assert_index_exact(&store);

    // 2. Moving a symbol between containers removes it from old container members
    store
        .apply_edit(EditBatch::new().with_upsert("sal:value:helper", "ctr:moved.sal", fn_int("helper", "x + 2")))
        .expect("move helper");
    assert!(!store.snapshot().containers["ctr:global.sal"].members.contains(&"sal:value:helper".to_string()));
    assert!(store.snapshot().containers["ctr:moved.sal"].members.contains(&"sal:value:helper".to_string()));
    assert_index_exact(&store);

    // 3. Moving a `use` symbol updates callers in old container & reanalyzes
    let mut ufiles = BTreeMap::new();
    ufiles.insert("m.sal".to_string(), "namespace m\n  public function foo(x: Int) returns Int\n    effects none\n  do\n    return x + 1\n  end\nend\n".to_string());
    ufiles.insert("a.sal".to_string(), "use m\nfunction runA(x: Int) returns Int\n  effects none\ndo\n  return foo(x)\nend\n".to_string());
    ufiles.insert("b.sal".to_string(), "function runB(x: Int) returns Int\n  effects none\ndo\n  return m::foo(x)\nend\n".to_string());
    let mut ustore = SalStore::from_map(&ufiles).expect("use store");
    let use_id = ustore
        .snapshot()
        .live_symbols()
        .find_map(|(id, sv)| (sv.kind == "use").then(|| id.clone()))
        .expect("use sym");
    assert!(matches!(
        ustore.apply_edit(EditBatch::new().with_upsert(&use_id, "ctr:b.sal", "use m\n")),
        Err(StoreError::ValidationFailed(_))
    ));
    ustore
        .apply_edit(
            EditBatch::new()
                .with_upsert(&use_id, "ctr:b.sal", "use m\n")
                .with_upsert("sal:value:runA", "ctr:a.sal", fn_int("runA", "m::foo(x)")),
        )
        .expect("move use + update runA");
    assert!(!ustore.snapshot().containers["ctr:a.sal"].members.contains(&use_id));
    assert_index_exact(&ustore);

    // 4. Contract-changing `Fn`-returning edit reanalyzes direct callers
    let fn_src = "\
function f(x: Int) returns Int
  effects none
do
  return x + 1
end

function makeCb() returns Fn(Int) returns Int
  effects none
do
  return function(x: Int) returns Int do
    return x + 2
  end
end

function useCb(x: Int) returns Int
  effects none
do
  let f = makeCb()
  return f(x)
end
";
    let mut fstore = SalStore::from_source("cb.sal", fn_src).expect("cb store");
    assert!(fstore.get_callers(&"sal:value:f".to_string()).is_empty());
    assert_index_exact(&fstore);
    fstore
        .apply_edit(
            EditBatch::new()
                .with_upsert("sal:value:makeCb", "ctr:cb.sal", "function makeCb() returns Int\n  effects none\ndo\n  return 7\nend\n")
                .with_upsert("sal:value:useCb", "ctr:cb.sal", "function useCb(x: Int) returns Int\n  effects none\ndo\n  let v = makeCb()\n  return f(v + x)\nend\n"),
        )
        .expect("update makeCb + useCb");
    assert_eq!(fstore.get_callers(&"sal:value:f".to_string()), vec!["sal:value:useCb".to_string()]);
    assert_index_exact(&fstore);
}

#[test]
fn m4_rev_overflow_at_u64_max_fails_closed_without_mutation() {
    let store = chain_store();
    let archive = store.export_archive().expect("export");
    let raw = mutate_and_resign(&archive, |p| p.rev = u64::MAX);
    let mut maxed = SalStore::import_archive(&raw).expect("import u64::MAX rev");
    assert_eq!(maxed.rev(), u64::MAX);
    let before = maxed.get_symbol(&LEAF_ID.to_string()).expect("leaf");

    let err = maxed
        .apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x + 99")))
        .expect_err("u64::MAX rev overflow must fail");
    assert!(matches!(err, StoreError::ArchiveFormatError(msg) if msg.contains("overflow")));
    assert_eq!(maxed.rev(), u64::MAX);
    assert_eq!(maxed.get_symbol(&LEAF_ID.to_string()).expect("leaf unchanged"), before);
}

#[test]
fn l2_symbol_manifest_rejects_unknown_fields_dup_keys_bad_names_and_empty_opts() {
    let bad_jsons = [
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{},"link_flags":[],"entry_symbols":[],"extra":1}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"a":{"content_key":"k","extra":1}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"a":{"content_key":"k1"},"a":{"content_key":"k2"}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":".","targets":[],"dependencies":{},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"..","targets":[],"dependencies":{},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"a..b","targets":[],"dependencies":{},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"1bad":{"content_key":"k"}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"a.b::c":{"content_key":"k"}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"acme.util":{"content_key":"k1"},"acme::util":{"content_key":"k2"}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"a":{"content_key":"k","contract_hash":""}},"link_flags":[],"entry_symbols":[]}"#,
        r#"{"schema_version":1,"package_name":"app","targets":[],"dependencies":{"a":{"content_key":"k","signer_key_id":"   "}},"link_flags":[],"entry_symbols":[]}"#,
    ];
    for raw in bad_jsons {
        assert!(parse_manifest_symbol(raw).is_err(), "expected rejection for: {raw}");
    }
}

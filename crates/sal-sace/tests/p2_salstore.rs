//! Integration tests for Phase 2 Milestone 1B & 4: `SalStore` v1 6-op wire protocol,
//! atomic rollback, exact `get_callers`, `changed_since(rev)`, offline `.salstore` archives,
//! symbol-stored workspace manifests, and comment-preserving projection + cache integration.

#[path = "p2_salstore/audit.rs"]
mod audit;

use sace_engine::LanguageAdapter;
use sace_model::SymbolId;
use sal_core::{CapabilityTier, Item, TargetCompat, TargetId};
use sal_sace::{
    ARCHIVE_FORMAT, ArtifactKind, CompiledBlob, EditBatch, MANIFEST_SCHEMA_VERSION, ManifestDep,
    PROTOCOL_VERSION, PackageCertificate, SalAdapter, SalStore, SalValidationCache, StoreError,
    WorkspaceManifest, insert_manifest_into_snapshot, load_manifest_from_snapshot,
    manifest_symbol_id, parse_manifest_symbol, plan_work_set, render_manifest_symbol,
    resolve_manifest_deps,
};
use std::collections::{BTreeMap, BTreeSet};

const CTR_APP: &str = "ctr:app.sal";
const LEAF_ID: &str = "sal:value:leaf";
const HELPER_ID: &str = "sal:value:helper";
const ENTRY_ID: &str = "sal:value:entry";
const LEAF_SRC: &str = "-- Computes baseline offset.\nfunction leaf(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";
const HELPER_SRC: &str = "-- Scales leaf output.\nfunction helper(x: Int) returns Int\n  effects none\ndo\n  return leaf(x) + 10\nend\n";
const ENTRY_SRC: &str = "-- Public workspace entry.\nfunction entry(x: Int) returns Int\n  effects none\ndo\n  return helper(x) * 2\nend\n";

fn fn_int(name: &str, expr: &str) -> String {
    format!("function {name}(x: Int) returns Int\n  effects none\ndo\n  return {expr}\nend\n")
}

fn chain_store() -> SalStore {
    SalStore::from_source("app.sal", &format!("{LEAF_SRC}\n{HELPER_SRC}\n{ENTRY_SRC}"))
        .expect("import chain store")
}

fn assert_index_exact(store: &SalStore) {
    let adapter = SalAdapter::new();
    for sym_id in store.snapshot().symbols.keys() {
        let expected: Vec<SymbolId> = adapter.impacted(store.snapshot(), sym_id).into_iter().collect();
        assert_eq!(store.get_callers(sym_id), expected, "IndexExact mismatch for `{sym_id}`");
    }
}

#[test]
fn salstore_v1_six_ops_and_derived_facts() {
    assert_eq!(PROTOCOL_VERSION, 1);
    let mut files = BTreeMap::new();
    files.insert("money.sal".to_string(), "function addFee(amount: Decimal, fee: Decimal) returns Decimal\n  effects none\ndo\n  return amount + fee\nend\n".to_string());
    files.insert("billing.sal".to_string(), "function charge(amount: Decimal) returns Decimal\n  effects none\ndo\n  return addFee(amount, 1.50)\nend\n".to_string());
    let mut store = SalStore::from_map(&files).expect("build store");
    let add_fee = "sal:value:addFee".to_string();
    let charge = "sal:value:charge".to_string();

    // Op 1: get_symbol (identity, contract, parsed body, outgoing edges, derived facts)
    let rec = store.get_symbol(&charge).expect("charge exists");
    assert_eq!(rec.symbol_id, charge);
    assert_eq!(rec.outgoing_edges, vec![add_fee.clone()]);
    assert!(matches!(rec.parsed_body, Some(Item::Fn(_))));
    let facts = rec.resource_facts.expect("derived resource_facts");
    assert!(facts.uses_decimal);
    assert_eq!(facts.capability_tier, CapabilityTier::Core64);
    assert_eq!(rec.target_compat[&TargetId::Rust], TargetCompat::Compatible);
    assert!(matches!(rec.target_compat[&TargetId::St], TargetCompat::Incompatible(_)));

    // Op 2: get_contract & Op 3: get_callers
    let contract = store.get_contract(&charge).expect("charge contract");
    assert_eq!(contract, rec.contract);
    assert!(store.get_contract(&"sal:value:missing".to_string()).is_none());
    assert_eq!(store.get_callers(&add_fee), vec![charge.clone()]);
    assert!(store.get_callers(&charge).is_empty());

    // Op 4: get_artifact (+ fail-closed tampered digest on put_artifact)
    let cert = PackageCertificate {
        content_key: "ck:billing:v1".to_string(),
        contract_hash: contract.contract_hash.clone(),
        algorithm: "ML-DSA-65".to_string(),
        signer_key_id: "key-prod-1".to_string(),
        signature_hex: "deadbeef".to_string(),
    };
    let blob = CompiledBlob::new("ck:billing:v1", ArtifactKind::WasmModule, "wasm", b"\0asm\x01\0\0\0".to_vec())
        .with_certificate(cert);
    store.put_artifact(blob.clone()).expect("put valid blob");
    assert_eq!(store.get_artifact("ck:billing:v1"), Some(&blob));
    assert!(store.get_artifact("ck:unknown").is_none());
    let mut bad_blob = blob;
    bad_blob.bytes.push(0xff);
    assert!(matches!(store.put_artifact(bad_blob), Err(StoreError::IntegrityMismatch { .. })));

    // Op 5 & 6: changed_since + apply_edit (body-only edit keeps contract hash identical)
    assert!(store.changed_since(0).is_empty());
    let rev1 = store
        .apply_edit(EditBatch::new().with_upsert(
            &charge,
            "ctr:billing.sal",
            "function charge(amount: Decimal) returns Decimal\n  effects none\ndo\n  return addFee(amount, 2.00)\nend\n",
        ))
        .expect("body-only edit succeeds");
    assert_eq!(rev1, 1);
    assert_eq!(store.changed_since(0), vec![charge.clone()]);
    assert!(store.changed_since(1).is_empty());
    assert_eq!(store.get_contract(&charge).expect("contract").contract_hash, contract.contract_hash);
}

#[test]
fn apply_edit_rolls_back_atomically_on_errors_and_commits_coordinated_batches() {
    let mut store = chain_store();
    let baseline_leaf = store.get_symbol(&LEAF_ID.to_string()).expect("leaf");
    let baseline_callers = store.get_callers(&LEAF_ID.to_string());

    assert_eq!(store.apply_edit(EditBatch::new()), Err(StoreError::EmptyBatch));
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, "function leaf( broken")),
        Err(StoreError::ParseFailed { .. })
    ));
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_upsert("sal:value:other", CTR_APP, LEAF_SRC)),
        Err(StoreError::SymbolIdMismatch { .. })
    ));
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x > 0"))),
        Err(StoreError::ValidationFailed(_))
    ));
    let leaf_bool = "function leaf(x: Int) returns Bool\n  effects none\ndo\n  return x > 0\nend\n";
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, leaf_bool)),
        Err(StoreError::ValidationFailed(diags)) if diags.iter().any(|d| d.symbol_id == HELPER_ID)
    ));
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_delete(LEAF_ID)),
        Err(StoreError::ValidationFailed(diags)) if diags.iter().any(|d| d.symbol_id == HELPER_ID)
    ));

    // Store state is completely untouched after all failed edits
    assert_eq!(store.rev(), 0);
    assert!(store.changed_since(0).is_empty());
    assert_eq!(store.get_symbol(&LEAF_ID.to_string()), Some(baseline_leaf));
    assert_eq!(store.get_callers(&LEAF_ID.to_string()), baseline_callers);

    // Atomic batch updating callee AND caller together succeeds in one revision
    let helper_bool = "function helper(x: Int) returns Int\n  effects none\ndo\n  if leaf(x)\n    return 10\n  end\n  return 0\nend\n";
    let rev = store
        .apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, leaf_bool).with_upsert(HELPER_ID, CTR_APP, helper_bool))
        .expect("coordinated batch commits");
    assert_eq!(rev, 1);
    assert_eq!(store.changed_since(0), vec![HELPER_ID.to_string(), LEAF_ID.to_string()]);
    assert_index_exact(&store);
}

#[test]
fn get_callers_exact_index_maintenance_across_edits_and_deletions() {
    let src = [
        fn_int("leafA", "x + 1"),
        fn_int("leafB", "x + 2"),
        fn_int("caller", "leafA(x)"),
        fn_int("observer", "leafA(x) + leafB(x)"),
    ]
    .join("\n");
    let mut store = SalStore::from_source("graph.sal", &src).expect("import graph");
    let (a, b) = ("sal:value:leafA".to_string(), "sal:value:leafB".to_string());
    let (caller, observer) = ("sal:value:caller".to_string(), "sal:value:observer".to_string());
    let extra = "sal:value:extra".to_string();

    assert_eq!(store.get_callers(&a), vec![caller.clone(), observer.clone()]);
    assert_eq!(store.get_callers(&b), vec![observer.clone()]);
    assert_index_exact(&store);

    // Retarget `caller` from `leafA` to `leafB`
    store.apply_edit(EditBatch::new().with_upsert(&caller, "ctr:graph.sal", fn_int("caller", "leafB(x)"))).expect("retarget");
    assert_eq!(store.get_callers(&a), vec![observer.clone()]);
    assert_eq!(store.get_callers(&b), vec![caller.clone(), observer.clone()]);
    assert_index_exact(&store);

    // Insert new symbol `extra` calling `leafA`
    store.apply_edit(EditBatch::new().with_upsert(&extra, "ctr:graph.sal", fn_int("extra", "leafA(x) * 3"))).expect("insert extra");
    assert_eq!(store.get_callers(&a), vec![extra, observer.clone()]);
    assert_index_exact(&store);

    // Unlink all callers of `leafB` and delete `leafB` in one atomic batch
    store
        .apply_edit(
            EditBatch::new()
                .with_upsert(&caller, "ctr:graph.sal", fn_int("caller", "leafA(x)"))
                .with_upsert(&observer, "ctr:graph.sal", fn_int("observer", "leafA(x)"))
                .with_delete(&b),
        )
        .expect("unlink and delete leafB");
    assert!(store.get_symbol(&b).is_none());
    assert!(store.get_callers(&b).is_empty());
    assert_index_exact(&store);
}

#[test]
fn changed_since_precision_and_deduplication_across_revisions() {
    let mut store = chain_store();
    assert!(store.changed_since(0).is_empty());
    assert_eq!(store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x + 2"))).expect("r1"), 1);
    assert_eq!(store.apply_edit(EditBatch::new().with_upsert(ENTRY_ID, CTR_APP, fn_int("entry", "helper(x) * 3"))).expect("r2"), 2);
    assert!(store.apply_edit(EditBatch::new().with_upsert(HELPER_ID, CTR_APP, "broken")).is_err());
    assert_eq!(store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x + 3"))).expect("r3"), 3);

    assert_eq!(store.changed_since(0), vec![ENTRY_ID.to_string(), LEAF_ID.to_string()]);
    assert_eq!(store.changed_since(1), vec![ENTRY_ID.to_string(), LEAF_ID.to_string()]);
    assert_eq!(store.changed_since(2), vec![LEAF_ID.to_string()]);
    assert!(store.changed_since(3).is_empty());
    assert!(store.changed_since(99).is_empty());
}

#[test]
fn offline_salstore_archive_roundtrip_and_fail_closed_verification() {
    let mut store = chain_store();
    store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, fn_int("leaf", "x + 7"))).expect("rev 1");
    let blob = CompiledBlob::new("ck:leaf:native", ArtifactKind::CompiledObject, "native", vec![0x7f, b'E', b'L', b'F']);
    store.put_artifact(blob.clone()).expect("put artifact");

    let archive_a = store.export_archive().expect("export A");
    let archive_b = store.export_archive().expect("export B");
    assert_eq!(archive_a, archive_b);
    assert!(archive_a.contains("\"protocol_version\": 1") && archive_a.contains(ARCHIVE_FORMAT));

    let restored = SalStore::import_archive(&archive_a).expect("import archive");
    assert_eq!(restored.rev(), 1);
    assert_eq!(restored.changed_since(0), vec![LEAF_ID.to_string()]);
    assert_eq!(restored.get_symbol(&LEAF_ID.to_string()), store.get_symbol(&LEAF_ID.to_string()));
    assert_eq!(restored.get_callers(&LEAF_ID.to_string()), vec![HELPER_ID.to_string()]);
    assert_eq!(restored.get_artifact("ck:leaf:native"), Some(&blob));

    // Fail closed on unsupported protocol_version, corrupt JSON, and tampered payload
    let v2 = r#"{"protocol_version": 2, "payload_sha256": "00", "payload": {}}"#;
    assert_eq!(
        SalStore::import_archive(v2).expect_err("v2 rejected"),
        StoreError::UnsupportedProtocolVersion { found: 2, supported: PROTOCOL_VERSION }
    );
    assert!(matches!(SalStore::import_archive("{not json"), Err(StoreError::ArchiveFormatError(_))));
    let tampered = archive_a.replacen("return x + 7", "return x + 8", 1);
    assert!(matches!(SalStore::import_archive(&tampered), Err(StoreError::IntegrityMismatch { .. })));

    // Fail closed even if envelope digest is forged around tampered artifact bytes
    let mut val: serde_json::Value = serde_json::from_str(&archive_a).expect("parse json");
    val["payload"]["artifacts"]["ck:leaf:native"]["bytes"] = serde_json::json!([1, 2, 3, 4]);
    let compact = serde_json::to_string(&val["payload"]).expect("compact payload");
    let mut h = <sha2::Sha256 as sha2::Digest>::new();
    sha2::Digest::update(&mut h, b"SALSTORE-V1\0");
    sha2::Digest::update(&mut h, compact.as_bytes());
    let forged_digest = sha2::Digest::finalize(h).iter().fold(String::new(), |mut acc, b| { use std::fmt::Write; let _ = write!(&mut acc, "{b:02x}"); acc });
    val["payload_sha256"] = serde_json::Value::String(forged_digest);
    let forged = serde_json::to_string(&val).expect("re-encode forged");
    assert!(matches!(SalStore::import_archive(&forged), Err(StoreError::IntegrityMismatch { .. })));
}

#[test]
fn symbol_stored_workspace_manifest_roundtrip_and_dep_resolution() {
    let mut store = chain_store();
    let entry_contract = store.get_contract(&ENTRY_ID.to_string()).expect("entry");
    let cert = PackageCertificate {
        content_key: "ck:sal.web:abc123".to_string(),
        contract_hash: "cafebabe".to_string(),
        algorithm: "ML-DSA-65".to_string(),
        signer_key_id: "sal-release-key".to_string(),
        signature_hex: "0123456789abcdef".to_string(),
    };
    let dep_blob = CompiledBlob::new("ck:sal.web:abc123", ArtifactKind::WasmModule, "wasm", b"wasm-sal-web".to_vec())
        .with_certificate(cert);
    let mut deps = BTreeMap::new();
    deps.insert(
        "sal.web".to_string(),
        ManifestDep {
            content_key: "ck:sal.web:abc123".to_string(),
            contract_hash: Some("cafebabe".to_string()),
            signer_key_id: Some("sal-release-key".to_string()),
        },
    );
    let manifest = WorkspaceManifest {
        schema_version: MANIFEST_SCHEMA_VERSION,
        package_name: "acme-app".to_string(),
        targets: [TargetId::Native, TargetId::Wasm].into_iter().collect(),
        dependencies: deps,
        link_flags: vec!["-lm".to_string(), "--export-dynamic".to_string()],
        entry_symbols: [ENTRY_ID.to_string()].into_iter().collect(),
    };

    let rendered = render_manifest_symbol(&manifest).expect("render manifest");
    assert_eq!(parse_manifest_symbol(&rendered).expect("parse manifest"), manifest);

    let manifest_id = manifest_symbol_id("acme-app");
    assert_eq!(manifest_id, "sal:manifest:acme-app");
    store.apply_edit(EditBatch::new().with_upsert_manifest(&manifest_id, &rendered)).expect("upsert manifest");
    assert_eq!(load_manifest_from_snapshot(store.snapshot(), "acme-app").expect("load manifest"), manifest);

    // Invalid manifest edit rolls back atomically
    let rev_before = store.rev();
    assert!(matches!(
        store.apply_edit(EditBatch::new().with_upsert_manifest(&manifest_id, "{invalid}")),
        Err(StoreError::ManifestError(_))
    ));
    assert_eq!(store.rev(), rev_before);

    // Missing artifact fails closed; adding artifact resolves cleanly
    assert!(resolve_manifest_deps(&manifest, &store).is_err());
    store.put_artifact(dep_blob).expect("put dep artifact");
    let resolved = resolve_manifest_deps(&manifest, &store).expect("resolve deps");
    assert_eq!(resolved.package_name, "acme-app");
    assert!(resolved.dependencies["sal.web"].has_certificate);
    assert_eq!(resolved.link_flags, vec!["-lm", "--export-dynamic"]);

    // Archive round-trip preserves symbol-stored manifest & direct snapshot helper round-trips
    let archive = store.export_archive().expect("export with manifest");
    let restored = SalStore::import_archive(&archive).expect("import with manifest");
    assert_eq!(load_manifest_from_snapshot(restored.snapshot(), "acme-app").expect("restored"), manifest);
    let mut snap = store.snapshot().clone();
    assert_eq!(insert_manifest_into_snapshot(&mut snap, &manifest).expect("insert"), manifest_id);
    assert_eq!(store.get_contract(&ENTRY_ID.to_string()).expect("entry live"), entry_contract);
}

#[test]
fn comment_preserving_projection_and_scoped_validation_cache_integration() {
    let mut store = chain_store();
    let all: BTreeSet<SymbolId> = [LEAF_ID, HELPER_ID, ENTRY_ID].into_iter().map(str::to_string).collect();
    let mut cache = SalValidationCache::new();

    let cold = cache.validate_scoped_cached(store.snapshot(), &all).expect("cold pass");
    assert_eq!((cold.cache_misses, cold.cache_hits), (3, 0));

    let snap_before = store.snapshot().clone();
    let updated_leaf = "-- Updated doc comment preserved.\nfunction leaf(x: Int) returns Int\n  effects none\ndo\n  return x + 42\nend\n";
    assert_eq!(store.apply_edit(EditBatch::new().with_upsert(LEAF_ID, CTR_APP, updated_leaf)).expect("edit"), 1);

    let changed: BTreeSet<SymbolId> = store.changed_since(0).into_iter().collect();
    let work_set = plan_work_set(&snap_before, store.snapshot(), &changed);
    assert_eq!(work_set, [LEAF_ID.to_string()].into_iter().collect());

    let inc = cache.validate_scoped_cached(store.snapshot(), &work_set).expect("inc pass");
    assert_eq!((inc.cache_misses, inc.cache_hits), (1, 0));

    let warm = cache.validate_scoped_cached(store.snapshot(), &all).expect("warm pass");
    assert_eq!((warm.cache_hits, warm.cache_misses), (3, 0));

    let projected = store.project_container(&CTR_APP.to_string()).expect("project container");
    let text = &projected.files["app.sal"];
    assert!(text.contains("-- Updated doc comment preserved."));
    assert!(text.contains("-- Scales leaf output."));
    assert!(text.contains("-- Public workspace entry."));
    assert!(text.contains("return x + 42"));
    assert_eq!(projected.maps["app.sal"].len(), 3);
}

#[test]
fn manifest_artifact_target_parsing_accepts_canonical_nine_and_rejects_source_only_overrides() {
    let all_nine: BTreeSet<TargetId> = [
        TargetId::Native, TargetId::Wasm, TargetId::C11, TargetId::Rust, TargetId::Swift,
        TargetId::Kotlin, TargetId::Js, TargetId::Wgsl, TargetId::St,
    ]
    .into_iter()
    .collect();
    for raw in ["native", "wasm", "c", "c11", "rust", "swift", "kotlin", "js", "wgsl", "st", "plc"] {
        let mut store = chain_store();
        let key = format!("ck:dep:{raw}");
        store.put_artifact(CompiledBlob::new(&key, ArtifactKind::EmitSource, raw, b"ok".to_vec())).expect("put");
        let manifest = WorkspaceManifest {
            schema_version: MANIFEST_SCHEMA_VERSION,
            package_name: "target-check".to_string(),
            targets: all_nine.clone(),
            dependencies: BTreeMap::from([("dep.ok".to_string(), ManifestDep { content_key: key, contract_hash: None, signer_key_id: None })]),
            link_flags: Vec::new(),
            entry_symbols: [ENTRY_ID.to_string()].into_iter().collect(),
        };
        assert!(resolve_manifest_deps(&manifest, &store).is_ok(), "manifest should accept `{raw}`");
    }
    for raw in ["wasi", "embedded", "spirv", "msl", "hlsl", "cuda", "darwin", "ios", "linux", "android", "windows"] {
        let mut store = chain_store();
        let key = format!("ck:bad:{raw}");
        store.put_artifact(CompiledBlob::new(&key, ArtifactKind::EmitSource, raw, b"no".to_vec())).expect("put");
        let manifest = WorkspaceManifest {
            schema_version: MANIFEST_SCHEMA_VERSION,
            package_name: "target-check".to_string(),
            targets: all_nine.clone(),
            dependencies: BTreeMap::from([("dep.bad".to_string(), ManifestDep { content_key: key, contract_hash: None, signer_key_id: None })]),
            link_flags: Vec::new(),
            entry_symbols: [ENTRY_ID.to_string()].into_iter().collect(),
        };
        let err = resolve_manifest_deps(&manifest, &store).expect_err(&format!("manifest must reject `{raw}`"));
        assert!(err.contains("unrecognized target"), "`{raw}` error: {err}");
    }
    // Empty `manifest.targets` still validates non-empty artifact target names.
    for (raw, expect_ok) in [("wasm", true), ("wasi", false), ("cuda", false)] {
        let mut store = chain_store();
        let key = format!("ck:empty:{raw}");
        store.put_artifact(CompiledBlob::new(&key, ArtifactKind::EmitSource, raw, b"x".to_vec())).expect("put");
        let manifest = WorkspaceManifest {
            schema_version: MANIFEST_SCHEMA_VERSION,
            package_name: "empty-targets".to_string(),
            targets: BTreeSet::new(),
            dependencies: BTreeMap::from([("dep.x".to_string(), ManifestDep { content_key: key, contract_hash: None, signer_key_id: None })]),
            link_flags: Vec::new(),
            entry_symbols: [ENTRY_ID.to_string()].into_iter().collect(),
        };
        let res = resolve_manifest_deps(&manifest, &store);
        assert_eq!(res.is_ok(), expect_ok, "empty targets with `{raw}`: {res:?}");
    }
}

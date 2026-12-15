use sace_engine::LanguageAdapter;
use sace_model::{DependencyEdge, EdgeKind, SymbolId};
use sal_sace::{SalAdapter, SalValidationCache, plan_work_set};
use std::collections::BTreeSet;

const COLOR_V1: &str = "choice Color\n  Red\n  Blue\nend\n";
const COLOR_V2_PAYLOAD: &str = "choice Color\n  Red(code: Int)\n  Blue\nend\n";
const PICK_SRC: &str = "function pick() returns Int\n  let c = Red\n  match c\n    case Red\n      return 1\n    case Blue\n      return 2\n  end\nend\n";

#[test]
fn editing_choice_referenced_only_by_variant_invalidates_content_key_and_cache() {
    let adapter = SalAdapter::new();
    let src = format!("{COLOR_V1}\n{PICK_SRC}");
    let mut v1 = SalAdapter::import_source("colors.sal", &src).expect("import v1");

    // Simulate an overlay/stale-edge state where `pick` only has an unresolved variant edge
    // to `Red` (never naming `Color` directly in its signature or body).
    let pick_id: SymbolId = "sal:value:pick".to_string();
    let color_id: SymbolId = "sal:type:Color".to_string();
    let pick_sv = v1.symbols.get_mut(&pick_id).expect("pick exists");
    pick_sv.refs = BTreeSet::from([
        DependencyEdge { to: "Red".to_string(), kind: EdgeKind::Unresolved },
        DependencyEdge { to: "Blue".to_string(), kind: EdgeKind::Unresolved },
    ]);
    pick_sv.rehash();

    let mut cache = SalValidationCache::new();
    let pick_set = BTreeSet::from([pick_id.clone()]);
    let k1 = cache.compute_key(&v1, &pick_id).expect("key v1");
    assert!(
        k1.callee_contract_hashes.iter().any(|(id, _)| id == &color_id),
        "ContentKey must bind choice Color via variant Red: {:?}",
        k1.callee_contract_hashes
    );

    let rep1 = cache.validate_scoped_cached(&v1, &pick_set).expect("v1 validates");
    assert_eq!(rep1.cache_misses, 1);
    let rep1_hit = cache.validate_scoped_cached(&v1, &pick_set).expect("v1 cache hit");
    assert_eq!(rep1_hit.cache_hits, 1);

    // Edit Color so Red now requires a payload: `pick` becomes invalid!
    let mut v2 = v1.clone();
    v2.symbols.get_mut(&color_id).expect("color exists").body = COLOR_V2_PAYLOAD.to_string();
    let color_view = v2.symbols[&color_id].clone();
    let (refs, contract) = adapter.analyze_symbol(&v2, &color_view).expect("analyze Color v2");
    let color_sv = v2.symbols.get_mut(&color_id).expect("color exists");
    color_sv.refs = refs;
    color_sv.contract = contract;
    color_sv.rehash();

    let k2 = cache.compute_key(&v2, &pick_id).expect("key v2");
    assert_ne!(k1, k2, "editing choice Color must invalidate pick's ContentKey");

    let work = plan_work_set(&v1, &v2, &BTreeSet::from([color_id]));
    assert!(work.contains(&pick_id), "plan_work_set must include variant-only caller pick: {work:?}");

    let err = cache
        .validate_scoped_cached(&v2, &pick_set)
        .expect_err("pick must be re-validated and rejected after Color edit");
    assert!(!err.is_empty());
    assert_eq!(cache.stats().misses, 2, "must not return a stale cache hit");
}

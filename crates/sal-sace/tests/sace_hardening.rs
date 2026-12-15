use sace_engine::LanguageAdapter;
use sace_model::{Snapshot, SymbolId};
use sal_sace::{SalAdapter, SalValidationCache, plan_work_set};
use std::collections::{BTreeMap, BTreeSet};

fn assert_transitive_invalidation(
    v1_src: &str,
    target_type_id: &str,
    v2_target_body: &str,
    consumer_id: &str,
    expected_work_set_members: &[&str],
) {
    let adapter = SalAdapter::new();
    let v1 = SalAdapter::import_source("chain.sal", v1_src).expect("import v1");
    let all: BTreeSet<SymbolId> = v1.symbols.keys().cloned().collect();
    let only_consumer: BTreeSet<SymbolId> = BTreeSet::from([consumer_id.to_string()]);

    // Cold scoped validation on ONLY the consumer must succeed (proving >2-hop closure).
    adapter
        .validate_scoped(&v1, &only_consumer)
        .expect("cold scoped validation on v1 consumer must pass");

    let mut cache = SalValidationCache::new();
    cache
        .validate_scoped_cached(&v1, &all)
        .expect("warm cache on v1 passes");
    let key_v1 = cache
        .compute_key(&v1, &consumer_id.to_string())
        .expect("v1 consumer key");

    let mut v2 = v1.clone();
    v2.symbols
        .get_mut(target_type_id)
        .expect("target exists")
        .body = v2_target_body.to_string();
    let updated_view = v2.symbols[target_type_id].clone();
    let (refs, contract) = adapter
        .analyze_symbol(&v2, &updated_view)
        .expect("analyze v2 target");
    let sv = v2.symbols.get_mut(target_type_id).expect("target exists");
    sv.refs = refs;
    sv.contract = contract;
    sv.rehash();

    let key_v2 = cache
        .compute_key(&v2, &consumer_id.to_string())
        .expect("v2 consumer key");
    assert_ne!(
        key_v1, key_v2,
        "consumer ContentKey must change when transitive type `{target_type_id}` changes"
    );

    let edited: BTreeSet<SymbolId> = BTreeSet::from([target_type_id.to_string()]);
    let work_set = plan_work_set(&v1, &v2, &edited);
    for member in expected_work_set_members {
        assert!(
            work_set.contains(*member),
            "expected `{member}` in work_set, got: {work_set:?}"
        );
    }

    let warm_err = cache
        .validate_scoped_cached(&v2, &work_set)
        .expect_err("warm cache must reject breaking transitive type change");
    assert!(
        warm_err.iter().any(|d| d.symbol_id == consumer_id),
        "expected diagnostic on `{consumer_id}`, got: {warm_err:?}"
    );

    let cold_err = adapter
        .validate_scoped(&v2, &all)
        .expect_err("cold validation must also reject breaking transitive type change");
    assert!(
        cold_err.iter().any(|d| d.symbol_id == consumer_id),
        "expected cold diagnostic on `{consumer_id}`, got: {cold_err:?}"
    );
}

#[test]
fn transitive_nested_record_change_invalidates_entry() {
    let v1_src = r#"
record Inner
  value: Int
end

record Outer
  inner: Inner
end

function entry(box: Outer) returns Int
  effects none
do
  return box.inner.value
end
"#;
    let v2_inner = "record Inner\n  value: Bool\nend\n";
    assert_transitive_invalidation(
        v1_src,
        "sal:type:Inner",
        v2_inner,
        "sal:value:entry",
        &["sal:type:Inner", "sal:type:Outer", "sal:value:entry"],
    );
}

#[test]
fn transitive_extern_return_record_change_invalidates_caller() {
    let v1_src = r#"
record R
  a: Int
end

extern function g() returns R
  effects [ffi]

function f() returns Int
  effects [ffi]
do
  return g().a
end
"#;
    let v2_r = "record R\n  a: Bool\nend\n";
    assert_transitive_invalidation(
        v1_src,
        "sal:type:R",
        v2_r,
        "sal:value:f",
        &["sal:type:R", "sal:value:g", "sal:value:f"],
    );
}

#[test]
fn three_hop_chains_validate_cold_and_invalidate_warm_cache() {
    let record_chain_v1 = r#"
record D
  value: Int
end

record C
  d: D
end

record B
  c: C
end

function a(x: B) returns Int
  effects none
do
  return x.c.d.value
end
"#;
    let d_v2 = "record D\n  value: Bool\nend\n";
    assert_transitive_invalidation(
        record_chain_v1,
        "sal:type:D",
        d_v2,
        "sal:value:a",
        &["sal:type:D", "sal:type:C", "sal:type:B", "sal:value:a"],
    );

    let mixed_chain_v1 = r#"
record D
  value: Int
end

record C
  d: D
end

extern function b() returns C
  effects [ffi]

function a() returns Int
  effects [ffi]
do
  return b().d.value
end
"#;
    assert_transitive_invalidation(
        mixed_chain_v1,
        "sal:type:D",
        d_v2,
        "sal:value:a",
        &["sal:type:D", "sal:type:C", "sal:value:b", "sal:value:a"],
    );
}

#[test]
fn duplicate_live_symbol_cannot_hide_behind_cached_key() {
    let src = r#"
function helper() returns Int
  effects none
do
  return 1
end

function caller() returns Int
  effects none
do
  return helper()
end
"#;
    let adapter = SalAdapter::new();
    let v1 = SalAdapter::import_source("dup_cache.sal", src).expect("import valid v1");
    let caller_id = "sal:value:caller".to_string();
    let all: BTreeSet<SymbolId> = v1.symbols.keys().cloned().collect();

    let mut cache = SalValidationCache::new();
    cache
        .validate_scoped_cached(&v1, &all)
        .expect("v1 validates");
    let key_v1 = cache.compute_key(&v1, &caller_id).expect("v1 key");

    let mut v2: Snapshot = v1.clone();
    let mut dup_helper = v2.symbols["sal:value:helper"].clone();
    dup_helper.symbol_id = "sal:value:helper_dup".to_string();
    dup_helper.rehash();
    v2.symbols.insert(dup_helper.symbol_id.clone(), dup_helper);

    let key_v2 = cache.compute_key(&v2, &caller_id).expect("v2 key");
    assert_ne!(
        key_v1, key_v2,
        "duplicate display-name declaration must invalidate cached key"
    );

    let all_v2: BTreeSet<SymbolId> = v2.symbols.keys().cloned().collect();
    assert!(
        cache.validate_scoped_cached(&v2, &all_v2).is_err(),
        "warm cache must reject duplicate declaration"
    );
    assert!(
        adapter.validate_scoped(&v2, &all_v2).is_err(),
        "cold validation must reject duplicate declaration"
    );
}

#[test]
fn import_rejects_duplicate_definitions_in_source_and_map() {
    let dup_single = r#"
function h() returns Int
  effects none
do
  return true
end

function h() returns Int
  effects none
do
  return 1
end
"#;
    let err_single = SalAdapter::import_source("dup.sal", dup_single)
        .expect_err("duplicate function in single file must be rejected");
    assert!(
        err_single.contains("duplicate"),
        "expected duplicate error, got: {err_single}"
    );

    let mut cross_file_fn = BTreeMap::new();
    cross_file_fn.insert(
        "a.sal".to_string(),
        "function h() returns Int\n  effects none\ndo\n  return 1\nend\n".to_string(),
    );
    cross_file_fn.insert(
        "b.sal".to_string(),
        "extern function h() returns Int\n  effects [ffi]\n".to_string(),
    );
    let err_map_fn = SalAdapter::import_map(&cross_file_fn)
        .expect_err("duplicate function across files must be rejected");
    assert!(
        err_map_fn.contains("duplicate"),
        "expected duplicate error, got: {err_map_fn}"
    );

    let mut cross_file_type = BTreeMap::new();
    cross_file_type.insert(
        "a.sal".to_string(),
        "record Box\n  v: Int\nend\n".to_string(),
    );
    cross_file_type.insert("b.sal".to_string(), "unit Box: Int\n".to_string());
    let err_map_type = SalAdapter::import_map(&cross_file_type)
        .expect_err("duplicate type symbol across files must be rejected");
    assert!(
        err_map_type.contains("duplicate"),
        "expected duplicate error, got: {err_map_type}"
    );
}

#[test]
fn rename_preserves_field_access_and_named_argument_labels() {
    let adapter = SalAdapter::new();

    let (renamed, count) = adapter
        .rename_symbol_body(
            "sal",
            "function demo(p: Pair) returns Int do\n  return x() + p.x + make(x: x())\nend\n",
            "x",
            "y",
            false,
        )
        .expect("rename call expr");
    assert_eq!(count, 2);
    assert!(renamed.contains("return y() + p.x + make(x: y())"), "{renamed}");

    let (unchanged, zero_count) = adapter
        .rename_symbol_body("sal", "let a = Foo(x: 1)\nlet b = p . x\n", "x", "y", false)
        .expect("rename label and spaced member");
    assert_eq!(zero_count, 0);
    assert_eq!(unchanged, "let a = Foo(x: 1)\nlet b = p . x\n");

    let (param_safe, param_count) = adapter
        .rename_symbol_body(
            "sal",
            "function demo(x: Int) returns Int do\n  return x() + p.x + make(x : x())\nend\n",
            "x",
            "y",
            false,
        )
        .expect("rename with matching param name");
    assert_eq!(param_count, 2);
    assert!(param_safe.contains("function demo(x: Int)"), "{param_safe}");
    assert!(param_safe.contains("return y() + p.x + make(x : y())"), "{param_safe}");

    let (unit_renamed, unit_count) = adapter
        .rename_symbol_body("sal", "unit Cents: Int\n", "Cents", "Micros", true)
        .expect("rename unit declaration");
    assert_eq!(unit_count, 1);
    assert_eq!(unit_renamed, "unit Micros: Int\n");

    // Scope-aware rename: parameter/let/match shadowing + caller local named `new` all typecheck.
    let (f_xy, n_xy) = adapter
        .rename_symbol_body("sal", "function f(x: Int) returns Int do\n  return x + x()\nend\n", "x", "y", false)
        .expect("rename shadowed param");
    assert_eq!(n_xy, 1, "{f_xy}");
    assert!(f_xy.contains("return x + y()"), "{f_xy}");
    let m1 = sal_core::parse_module(&format!("function y() returns Int do\n  return 1\nend\n{f_xy}")).expect("parse m1");
    sal_core::check_module(&m1).expect("check m1");

    let (f_ct, n_ct) = adapter
        .rename_symbol_body(
            "sal",
            "function f(count: Int) returns Int do\n  let total = 10\n  return count + total + count()\nend\n",
            "count",
            "total",
            false,
        )
        .expect("rename count -> total with existing local total");
    assert_eq!(n_ct, 1, "{f_ct}");
    assert!(f_ct.contains("return count + total + total()"), "{f_ct}");
    let m2 = sal_core::parse_module(&format!("function total() returns Int do\n  return 1\nend\n{f_ct}")).expect("parse m2");
    sal_core::check_module(&m2).expect("check m2");

    let shadow_src = "function g(m: Maybe, rec: Box) returns Int do\n  let item = item() + rec.item\n  let b = Box(item: 1)\n  match m\n    case Just(item)\n      return item + b.item + item()\n    case Empty\n      return item + item()\n  end\nend\n";
    let (shadow_out, shadow_n) = adapter
        .rename_symbol_body("sal", shadow_src, "item", "fresh", false)
        .expect("rename with let/match/field/label shadowing");
    assert_eq!(shadow_n, 3, "{shadow_out}");
    assert!(shadow_out.contains("let item = fresh() + rec.item"), "{shadow_out}");
    assert!(shadow_out.contains("let b = Box(item: 1)"), "{shadow_out}");
    assert!(shadow_out.contains("case Just(item)\n      return item + b.item + fresh()"), "{shadow_out}");
    assert!(shadow_out.contains("case Empty\n      return item + fresh()"), "{shadow_out}");
    let m3 = sal_core::parse_module(&format!(
        "record Box\n  item: Int\nend\nchoice Maybe\n  Just(v: Int)\n  Empty\nend\nfunction fresh() returns Int do\n  return 1\nend\n{shadow_out}"
    )).expect("parse m3");
    sal_core::check_module(&m3).expect("check m3");
}

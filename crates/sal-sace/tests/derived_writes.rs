//! `SalAdapter::compute_derived_writes`: moving a helper re-binds its untouched callers, while
//! deleting it with no replacement is still rejected by SAL's typechecker.

use sace_engine::{CommitEngine, CommitError, LanguageAdapter};
use sace_model::{Snapshot, SymbolId, SymbolVersion};
use sal_sace::SalAdapter;
use std::collections::{BTreeMap, BTreeSet};

const OLD_HELPER: &str = "sal:value:a::helper";
const NEW_HELPER: &str = "sal:value:b::helper";
const CALLER: &str = "sal:value:caller";
const A_WITH_HELPER: &str = "namespace a\n  public function helper() returns Int\n    return 1\n  end\n\n  public function keep() returns Int\n    return 3\n  end\nend\n";
const B_WITHOUT_HELPER: &str = "namespace b\n  public function other() returns Int\n    return 2\n  end\nend\n";
const A_WITHOUT_HELPER: &str = "namespace a\n  public function keep() returns Int\n    return 3\n  end\nend\n";
const B_WITH_HELPER: &str = "namespace b\n  public function helper() returns Int\n    return 1\n  end\n\n  public function other() returns Int\n    return 2\n  end\nend\n";
const APP: &str = "use a\nuse b\n\nfunction caller() returns Int\n  return helper() + keep() + other()\nend\n";

fn import(a: &str, b: &str) -> Snapshot {
    let files = BTreeMap::from([
        ("lib/a.sal".to_string(), a.to_string()),
        ("lib/b.sal".to_string(), b.to_string()),
        ("app.sal".to_string(), APP.to_string()),
    ]);
    SalAdapter::import_map(&files).expect("import multi-file snapshot")
}

fn ref_targets(sv: &SymbolVersion) -> BTreeSet<String> {
    sv.refs.iter().map(|e| e.to.clone()).collect()
}

/// `writes` deleting `a::helper` (and, if `moved`, adding `b::helper` from the moved layout).
fn delete_helper_writes(base: &Snapshot, moved: bool) -> BTreeMap<SymbolId, SymbolVersion> {
    let mut dead = base.symbols[OLD_HELPER].clone();
    dead.alive = false;
    dead.rehash();
    let mut writes = BTreeMap::from([(OLD_HELPER.to_string(), dead)]);
    if moved {
        let after = import(A_WITHOUT_HELPER, B_WITH_HELPER);
        writes.insert(NEW_HELPER.to_string(), after.symbols[NEW_HELPER].clone());
    }
    writes
}

#[test]
fn baseline_caller_binds_old_helper() {
    let base = import(A_WITH_HELPER, B_WITHOUT_HELPER);
    let targets = ref_targets(&base.symbols[CALLER]);
    assert!(targets.contains(OLD_HELPER), "{targets:?}");
    assert!(!targets.contains(NEW_HELPER), "{targets:?}");
}

#[test]
fn no_deletions_derive_nothing() {
    let adapter = SalAdapter::new();
    let base = import(A_WITH_HELPER, B_WITHOUT_HELPER);
    let after = import(A_WITHOUT_HELPER, B_WITH_HELPER);
    let writes = BTreeMap::from([(NEW_HELPER.to_string(), after.symbols[NEW_HELPER].clone())]);
    assert!(adapter.compute_derived_writes(&base, &writes).is_empty());
}

#[test]
fn moved_helper_rebinds_untouched_caller_and_commits() {
    let adapter = SalAdapter::new();
    let base = import(A_WITH_HELPER, B_WITHOUT_HELPER);
    let writes = delete_helper_writes(&base, true);

    let derived = adapter.compute_derived_writes(&base, &writes);
    assert_eq!(derived.keys().collect::<Vec<_>>(), vec![CALLER], "{derived:?}");
    let caller = &derived[CALLER];
    let old = &base.symbols[CALLER];
    assert_eq!(caller.body, old.body, "body untouched");
    assert_eq!(caller.contract, old.contract, "contract untouched");
    let targets = ref_targets(caller);
    assert!(targets.contains(NEW_HELPER), "{targets:?}");
    assert!(!targets.contains(OLD_HELPER), "{targets:?}");
    for kept in ["sal:value:a::keep", "sal:value:b::other"] {
        assert!(targets.contains(kept), "{kept} kept: {targets:?}");
    }

    let checked = CommitEngine::phase1_check(&adapter, &base, &writes, &BTreeSet::new());
    match checked {
        Ok(tx) => {
            assert!(tx.derived_writes.contains_key(CALLER));
            assert!(tx.checked_set.contains(CALLER));
        }
        Err(e) => panic!("moved helper must commit cleanly, got {e}: {e:?}"),
    }
}

#[test]
fn deleted_helper_without_replacement_is_still_rejected() {
    let adapter = SalAdapter::new();
    let base = import(A_WITH_HELPER, B_WITHOUT_HELPER);
    let writes = delete_helper_writes(&base, false);

    let derived = adapter.compute_derived_writes(&base, &writes);
    let targets = ref_targets(&derived[CALLER]);
    assert!(!targets.contains(OLD_HELPER), "{targets:?}");

    match CommitEngine::phase1_check(&adapter, &base, &writes, &BTreeSet::new()) {
        Ok(_) => panic!("a call to a deleted function must never commit"),
        Err(CommitError::ValidationFailed(diags)) => {
            assert!(diags.iter().any(|d| d.symbol_id == CALLER), "{diags:?}");
            assert!(
                diags.iter().all(|d| !d.message.contains("dangling resolved reference")),
                "rejected by SAL's typechecker, not the dangling-ref guard: {diags:?}"
            );
        }
        Err(other) => panic!("expected ValidationFailed, got {other:?}"),
    }
}

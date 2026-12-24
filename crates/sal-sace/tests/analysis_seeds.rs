//! A server checks a change against the changed files and what stored edges reach from them. A
//! declaration that a new call needs, in a file nothing leads to yet, has to be found by its text.

use sace_engine::LanguageAdapter;
use sace_model::{Snapshot, SymbolVersion};
use sal_sace::SalAdapter;
use std::collections::{BTreeMap, BTreeSet};

fn repo() -> Snapshot {
    let files = [
        ("one.sal", "namespace app.one\n  function f(n: Int64) returns Int64\n  do\n    return n\n  end\nend\n"),
        ("two.sal", "namespace app.two\n  public function g(n: Int64) returns Int64\n  do\n    return n\n  end\nend\n"),
        ("three.sal", "namespace app.one\n    function sib(n: Int64) returns Int64\n    do\n        return n\n    end\nend\n"),
        ("top.sal", "function top(n: Int64) returns Int64\ndo\n  return n\nend\n"),
        ("kinds.sal", "namespace app.kinds\n  public choice Color\n    Red\n    Green\n  end\n\n  public record Point\n    x: Int64\n  end\nend\n"),
        ("other.sal", "namespace app.other\n  function unrelated() returns Int64\n  do\n    return 1\n  end\nend\n"),
    ];
    let files = files.map(|(path, src)| (path.to_owned(), src.to_owned()));
    SalAdapter::import_map(&BTreeMap::from(files)).expect("import")
}

/// `one.sal` with `body` in place of `return n`, and the files whose text its patterns find.
fn slice_for(statement: &str) -> (Snapshot, String) {
    let mut snap = repo();
    let id = "sal:value:app::one::f".to_owned();
    let f = snap.symbols.get_mut(&id).expect("f");
    f.body = f.body.replace("return n", statement);
    let patterns = SalAdapter::new().analysis_seed_patterns(f);
    let found = |sv: &SymbolVersion| patterns.iter().any(|pattern| sv.body.contains(pattern));
    snap.symbols.retain(|other, sv| *other == id || found(sv));
    let kept: BTreeSet<_> = snap.symbols.values().map(|sv| sv.container_id.clone()).collect();
    snap.containers.retain(|container, _| kept.contains(container));
    for container in snap.containers.values_mut() {
        container.members.retain(|member| snap.symbols.contains_key(member));
    }
    (snap, id)
}

#[test]
fn a_new_call_finds_the_function_in_a_file_no_edge_leads_to() {
    for (statement, file) in [
        ("return app::two::g(n)", "ctr:two.sal"),
        ("return sib(n)", "ctr:three.sal"),
        ("return app::one::sib(n)", "ctr:three.sal"),
        ("return top(n)", "ctr:top.sal"),
    ] {
        let (snap, id) = slice_for(statement);
        let files: Vec<&str> = snap.containers.keys().map(String::as_str).collect();
        let mut want = vec!["ctr:one.sal", file];
        want.sort_unstable();
        assert_eq!(files, want, "{statement}");
        let checked = SalAdapter::new().validate_scoped(&snap, &BTreeSet::from([id]));
        assert!(checked.is_ok(), "{statement}: {checked:?}");
    }
}

#[test]
fn a_new_use_of_a_type_or_variant_finds_its_declaration() {
    for statement in [
        "let c = app::kinds::Color::Red\n  return n",
        "let c: app::kinds::Color = app::kinds::Red\n  return n",
        "let p = app::kinds::Point(n)\n  return n",
    ] {
        let (snap, _) = slice_for(statement);
        assert!(snap.containers.contains_key("ctr:kinds.sal"), "{statement}");
        assert!(!snap.containers.contains_key("ctr:other.sal"), "{statement}");
    }
}

/// SACE takes a change to a symbol found by its text for a reason to check again.
#[test]
fn names_with_a_stored_edge_are_not_looked_for() {
    let src = "function g() returns Int64\ndo\n  return 1\nend\n\nfunction f() returns Int64\ndo\n  return g()\nend\n";
    let snap = SalAdapter::import_source("m.sal", src).expect("import");
    for sv in snap.symbols.values() {
        assert_eq!(SalAdapter::new().analysis_seed_patterns(sv), Vec::<String>::new(), "{}", sv.symbol_id);
    }
}

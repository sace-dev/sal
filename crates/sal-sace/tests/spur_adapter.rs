//! Unit tests for the native Spur (`.spur`) SACE language adapter.

use sace_engine::LanguageAdapter;
use sal_sace::{SPUR_LANGUAGE, SalAdapter, SpurAdapter, spur_adapter_with_checker};

#[test]
fn spur_adapter_parses_individual_symbols_and_roundtrips_byte_exact() {
    let src = "\
namespace pkg.manifest
  use types::span

  choice ManifestTarget
    MtNative
    MtWasm
  end

  record PackageManifest
    name: String
    target: ManifestTarget
  end

  function manifestFileName() returns String
  do
    return \"spur.manifest.json\"
  end
end
";

    let adapter = SpurAdapter::new();
    assert_eq!(adapter.language(), SPUR_LANGUAGE);
    assert_eq!(
        adapter.language_for_path("pkg/manifest.spur").as_deref(),
        Some("spur")
    );
    assert_eq!(adapter.language_for_path("pkg/manifest.sal"), None);
    assert_eq!(
        SalAdapter::new()
            .language_for_path("pkg/manifest.sal")
            .as_deref(),
        Some("sal")
    );
    assert_eq!(SalAdapter::new().language_for_path("pkg/manifest.spur"), None);

    let snap = SpurAdapter::import_source("pkg/manifest.spur", src)
        .expect("import .spur source");
    let ctr = snap
        .containers
        .get("ctr:pkg/manifest.spur")
        .expect("container");
    assert_eq!(ctr.language, "spur");

    let kinds: Vec<(&str, &str)> = ctr
        .members
        .iter()
        .map(|id| {
            let sv = snap.symbols.get(id).expect("member symbol");
            assert_eq!(sv.language, "spur");
            assert!(
                id.starts_with("spur:"),
                "expected spur: symbol id prefix, got {id}"
            );
            (sv.kind.as_str(), sv.display_name.as_str())
        })
        .collect();

    assert_eq!(
        kinds,
        vec![
            ("use", "pkg::manifest::types::span"),
            ("choice", "pkg::manifest::ManifestTarget"),
            ("record", "pkg::manifest::PackageManifest"),
            ("fn", "pkg::manifest::manifestFileName"),
        ]
    );

    let projected = adapter
        .project_container(&snap, &"ctr:pkg/manifest.spur".to_string())
        .expect("project .spur container");
    assert_eq!(
        projected.files.get("pkg/manifest.spur").map(String::as_str),
        Some(src),
        "projected .spur bytes must match input byte-for-byte"
    );

    assert!(spur_adapter_with_checker(None).is_some());
    assert!(spur_adapter_with_checker(Some("embedded")).is_some());
    assert!(spur_adapter_with_checker(Some("project")).is_some());
    assert!(spur_adapter_with_checker(Some("bogus")).is_none());
}

#[test]
fn spur_adapter_supports_batch_a_b_and_c_syntax_roundtrip_byte_exact() {
    let src = "\
namespace demo::syntax
  use stdlib::io

  type Numbers = List<Int>

  flags AccessMask: UInt32
    Read = 1
    Write = 2
    ReadWrite = 3
  end

  must choice LinearResult
    Ok(value: Int)
    Err(code: Int)
  end

  must record Token
    id: Int
  end

  extern \"c_open_file\" unsafe function openRaw(path: String) returns Int effects [ffi, fs, proc]

  function id<t>(value: t) returns t
  do
    return value
  end

  function exercise(take tok: Token, mask: AccessMask) returns Int
    effects [alloc, io, log, net, hw, ffi, concurrent, fs, proc]
    guarantees alloc = 0, rc = 0,
      locks = 0
    guarantees no_recursion, static_scratch <= 256, deterministic
  do
    let moved = take tok
    var cur = take moved
    let Token(id: tid) = take cur
    let same = id<Int>(tid)
    var acc = 0
    for i in 0..=3
      acc = acc + i
    end
    defer do
      acc = acc + 1
    end
    match same
      case 0
        return AccessMask::Read as Int
      else
        return acc
    end
  end

  test \"batch syntax smoke\" effects [alloc, fs, proc]
  do
    let v = id<Int>(1)
    assert(v == 1)
  end
end
";

    let adapter = SpurAdapter::new();
    let snap = SpurAdapter::import_source("demo/syntax.spur", src)
        .expect("import Batch A/B/C .spur source");
    let ctr_id = "ctr:demo/syntax.spur".to_string();
    let ctr = snap.containers.get(&ctr_id).expect("container");

    let kinds: Vec<(&str, &str)> = ctr
        .members
        .iter()
        .map(|id| {
            let sv = snap.symbols.get(id).expect("symbol");
            adapter
                .parse_symbol(&sv.body)
                .unwrap_or_else(|e| panic!("parse_symbol failed for {id}: {e}"));
            (sv.kind.as_str(), sv.display_name.as_str())
        })
        .collect();

    assert_eq!(
        kinds,
        vec![
            ("use", "demo::syntax::stdlib::io"),
            ("type_alias", "demo::syntax::Numbers"),
            ("flags", "demo::syntax::AccessMask"),
            ("must_choice", "demo::syntax::LinearResult"),
            ("must_record", "demo::syntax::Token"),
            ("extern_fn", "demo::syntax::openRaw"),
            ("fn", "demo::syntax::id"),
            ("fn", "demo::syntax::exercise"),
            ("test", "demo::syntax::batch syntax smoke"),
        ]
    );

    let projected = adapter
        .project_container(&snap, &ctr_id)
        .expect("project container");
    assert_eq!(
        projected.files.get("demo/syntax.spur").map(String::as_str),
        Some(src),
        "projected .spur source must match byte-for-byte"
    );

    // Reject `flags ... do` per Batch A canonical syntax.
    let bad_flags = "flags Bad\ndo\n  A = 1\nend\n";
    assert!(SpurAdapter::import_source("bad.spur", bad_flags).is_err());

    // Reject mixed `.` and `::` in `namespace` header.
    let bad_ns = "namespace a::b.c\n  function f() do\n  end\nend\n";
    assert!(SpurAdapter::import_source("bad_ns.spur", bad_ns).is_err());

    // Token-aware rename works inside `namespace a::b`.
    let fn_sv = snap
        .symbols
        .get("spur:value:demo::syntax::exercise")
        .expect("exercise symbol");
    let (renamed, count) = adapter
        .rename_symbol_body("spur", &fn_sv.body, "demo::syntax::id", "demo::syntax::identity", false)
        .expect("rename inside namespace a::b");
    assert_eq!(count, 1);
    assert!(renamed.contains("identity<Int>(tid)"));
}

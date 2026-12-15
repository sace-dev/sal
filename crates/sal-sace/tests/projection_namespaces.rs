//! Regression tests for coalescing consecutive `namespace <path> ... end` wrappers in container
//! projection while preserving exact `SymbolMapEntry` spans, line offsets, and round-trip fidelity.

use sace_engine::LanguageAdapter;
use sace_model::{ProjectedContainer, Snapshot};
use sal_core::lexer::{count_lines, split_lines};
use sal_sace::SalAdapter;
use std::collections::BTreeSet;

fn assert_valid_symbol_map(projected: &ProjectedContainer, path: &str, expected_count: usize) {
    let text = &projected.files[path];
    let entries = &projected.maps[path];
    assert_eq!(entries.len(), expected_count, "expected {expected_count} map entries");
    let segments = sace_engine::slice::projected_segments(projected, path)
        .expect("sace_engine::slice::projected_segments must accept projected container");
    let mapped_segments = segments.iter().filter(|s| s.symbol_id.is_some()).count();
    assert_eq!(mapped_segments, expected_count, "sace_engine mapped segment count");
    let lines = split_lines(text);
    let mut cursor = 0usize;
    for entry in entries {
        assert!(entry.symbol_id.is_some(), "symbol entry missing id: {entry:?}");
        assert!(entry.start_byte >= cursor, "overlapping entries: {entry:?} after {cursor}");
        assert!(entry.end_byte > entry.start_byte, "empty entry: {entry:?}");
        assert!(entry.end_byte <= text.len(), "entry out of bounds: {entry:?}");
        let slice = &text[entry.start_byte..entry.end_byte];
        assert!(slice.ends_with('\n'), "entry must end with newline: {slice:?}");
        let expected_offset = count_lines(&text[..entry.start_byte]);
        assert_eq!(
            entry.line_offset as usize, expected_offset,
            "line_offset mismatch for {:?} on slice {slice:?}",
            entry.symbol_id
        );
        let first_slice_line = split_lines(slice).into_iter().next().unwrap_or_default();
        assert_eq!(
            lines[entry.line_offset as usize], first_slice_line,
            "line at line_offset does not match start of mapped slice for {:?}",
            entry.symbol_id
        );
        cursor = entry.end_byte;
    }
}

fn assert_round_trip_exact(adapter: SalAdapter, path: &str, snap1: &Snapshot, text: &str) {
    let snap2 = SalAdapter::import_source(path, text).expect("re-import projected source");
    assert_eq!(snap1.symbols.len(), snap2.symbols.len(), "symbol count changed on round-trip");
    for (id, sv1) in &snap1.symbols {
        let sv2 = snap2.symbols.get(id).expect("missing symbol after round-trip");
        assert_eq!(sv1.kind, sv2.kind, "{id} kind");
        assert_eq!(sv1.display_name, sv2.display_name, "{id} display_name");
        assert_eq!(sv1.namespace, sv2.namespace, "{id} namespace");
        assert_eq!(sv1.visibility, sv2.visibility, "{id} visibility");
        assert_eq!(sv1.contract.surface, sv2.contract.surface, "{id} contract");
        assert_eq!(sv1.contract.contract_hash, sv2.contract.contract_hash, "{id} contract_hash");
        assert_eq!(sv1.body, sv2.body, "{id} canonical body");
        assert_eq!(sv1.refs, sv2.refs, "{id} refs");
    }
    let all_ids: BTreeSet<String> = snap2.symbols.keys().cloned().collect();
    adapter.validate_scoped(&snap2, &all_ids).expect("re-imported snapshot validates with 0 diagnostics");
    // Projection must be a strict fixed point across import -> project -> import -> project.
    let ctr_id = format!("ctr:{path}");
    let proj1 = adapter.project_container(snap1, &ctr_id).expect("project 1");
    let proj2 = adapter.project_container(&snap2, &ctr_id).expect("project 2");
    assert_eq!(proj1.files, proj2.files, "projection text not idempotent");
    assert_eq!(proj1.maps, proj2.maps, "projection maps not idempotent");
}

#[test]
fn multi_symbol_stdlib_json_coalesces_into_single_namespace_block() {
    let src = "\
namespace stdlib.json
  record Token
    pos: Int
  end

  private function step(t: Token) returns Int effects none
  do
    return t.pos + 1
  end

  function first(x: Int) returns Int effects none
  do
    return step(Token(pos: x))
  end

  function second(x: Int) returns Int effects none
  do
    return first(x) + 1
  end

  function third(x: Int) returns Int effects none
  do
    return second(x) + 1
  end

  law thirdStep(x: Int)
    ensures third(x) == x + 3
  end
end
";
    let adapter = SalAdapter::new();
    let snap = SalAdapter::import_source("stdlib/json/mod.sal", src).expect("import");
    let projected = adapter
        .project_container(&snap, &"ctr:stdlib/json/mod.sal".to_string())
        .expect("project");
    let text = &projected.files["stdlib/json/mod.sal"];

    assert_eq!(text.matches("namespace stdlib.json").count(), 1, "expected exactly 1 namespace header:\n{text}");
    assert!(!text.contains("\nend\nend"), "must not emit ugly double `end`/`end`:\n{text}");
    assert!(text.starts_with("namespace stdlib.json\n  record Token\n"), "unexpected header:\n{text}");
    assert!(text.ends_with("\n  end\nend\n"), "unexpected footer:\n{text}");

    assert_valid_symbol_map(&projected, "stdlib/json/mod.sal", snap.symbols.len());
    assert_eq!(projected.maps["stdlib/json/mod.sal"][0].line_offset, 1);
    assert_round_trip_exact(adapter, "stdlib/json/mod.sal", &snap, text);
}

#[test]
fn mixed_namespaces_top_level_and_non_contiguous_runs_coalesce_cleanly() {
    let src = "\
namespace alpha
  unit Meters: Int
  function a1(x: Int) returns Int effects none
  do
    return x + 1
  end
  function a2(x: Int) returns Int effects none
  do
    return a1(x) + 1
  end
end

namespace beta.core
  function b1(x: Int) returns Int effects none
  do
    return alpha::a2(x)
  end
  function b2(x: Int) returns Int effects none
  do
    return b1(x) + 2
  end
end

function topLevel(x: Int) returns Int effects none
do
  return beta::core::b2(x)
end

test \"top level test\" effects none
do
  assertEq(topLevel(1), 5)
end

namespace alpha
  function a3(x: Int) returns Int effects none
  do
    return a2(x) + 10
  end
end
";
    let adapter = SalAdapter::new();
    let snap = SalAdapter::import_source("mixed.sal", src).expect("import");
    let projected = adapter
        .project_container(&snap, &"ctr:mixed.sal".to_string())
        .expect("project");
    let text = &projected.files["mixed.sal"];

    // Two contiguous runs of `alpha` (separated by `beta.core` + top-level), one run of `beta.core`.
    assert_eq!(text.matches("namespace alpha\n").count(), 2, "{text}");
    assert_eq!(text.matches("namespace beta.core\n").count(), 1, "{text}");
    // Top-level items stay verbatim at column 0.
    assert!(text.contains("\nfunction topLevel("), "{text}");
    assert!(text.contains("\ntest \"top level test\""), "{text}");

    assert_valid_symbol_map(&projected, "mixed.sal", snap.symbols.len());
    assert_round_trip_exact(adapter, "mixed.sal", &snap, text);
}

#[test]
fn single_namespaced_symbol_and_dead_symbol_between_same_namespace_work() {
    let adapter = SalAdapter::new();
    let single = "namespace solo\n  function one() returns Int effects none\n  do\n    return 1\n  end\nend\n";
    let snap = SalAdapter::import_source("solo.sal", single).expect("import");
    let projected = adapter.project_container(&snap, &"ctr:solo.sal".to_string()).expect("project");
    let text = &projected.files["solo.sal"];
    assert_eq!(text.matches("namespace solo\n").count(), 1, "{text}");
    assert_valid_symbol_map(&projected, "solo.sal", 1);
    assert_eq!(projected.maps["solo.sal"][0].line_offset, 1);
    assert_round_trip_exact(adapter, "solo.sal", &snap, text);

    // Dead symbol between two live symbols in `namespace pkg` must not split the coalesced block.
    let with_gap = "\
namespace pkg
  function keep1() returns Int effects none
  do
    return 1
  end
end
function removed() returns Int effects none
do
  return 0
end
namespace pkg
  function keep2() returns Int effects none
  do
    return keep1() + 1
  end
end
";
    let mut gap_snap = SalAdapter::import_source("gap.sal", with_gap).expect("import");
    gap_snap.symbols.get_mut("sal:value:removed").expect("removed").alive = false;
    let gap_proj = adapter.project_container(&gap_snap, &"ctr:gap.sal".to_string()).expect("project");
    let gap_text = &gap_proj.files["gap.sal"];
    assert_eq!(gap_text.matches("namespace pkg\n").count(), 1, "{gap_text}");
    assert!(!gap_text.contains("removed"), "{gap_text}");
    assert_valid_symbol_map(&gap_proj, "gap.sal", 2);
}

#[test]
fn never_strips_inner_end_comments_or_double_indents_hand_formatted_bodies() {
    let adapter = SalAdapter::new();
    let base = "function a() returns Int effects none\ndo\n  return 1\nend\nfunction b() returns Int effects none\ndo\n  return 2\nend\n";
    let mut snap = SalAdapter::import_source("tricky.sal", base).expect("import");

    // 1. Two consecutive `namespace x` blocks in one body: stripping outer `namespace x` and final
    //    `end` would leave a stray inner `end` and break parsing — must be emitted verbatim.
    let double_ns = "namespace x\n  function p() returns Int\n    return 1\n  end\nend\nnamespace x\n  function q() returns Int\n    return 2\n  end\nend\n";
    snap.symbols.get_mut("sal:value:a").expect("a").body = double_ns.to_string();
    // 2. Leading comment outside `namespace x` must not be dropped.
    let commented = "-- outer doc\nnamespace x\n  function r() returns Int\n    return 3\n  end\nend\n";
    snap.symbols.get_mut("sal:value:b").expect("b").body = commented.to_string();

    let projected = adapter.project_container(&snap, &"ctr:tricky.sal".to_string()).expect("project");
    let text = &projected.files["tricky.sal"];
    assert!(text.contains(double_ns), "double_ns must be preserved verbatim:\n{text}");
    assert!(text.contains(commented), "commented must be preserved verbatim:\n{text}");
    assert_valid_symbol_map(&projected, "tricky.sal", 2);
    // Re-parsing must still succeed cleanly with zero errors.
    sal_core::parse_module(text).expect("verbatim tricky projection still parses");

    // 3. Hand-indented bodies inside `namespace hand` must coalesce without double-indenting.
    let mut hand_snap = SalAdapter::import_source("hand.sal", base).expect("import");
    hand_snap.symbols.get_mut("sal:value:a").expect("a").body =
        "namespace hand\n  -- keep doc\n  function a() returns Int\n    return 1\n  end\nend\n".to_string();
    hand_snap.symbols.get_mut("sal:value:b").expect("b").body =
        "namespace hand\n  function b() returns Int\n    return 2\n  end\nend\n".to_string();
    let hand_proj = adapter.project_container(&hand_snap, &"ctr:hand.sal".to_string()).expect("project");
    let hand_text = &hand_proj.files["hand.sal"];
    assert_eq!(hand_text.matches("namespace hand\n").count(), 1, "{hand_text}");
    assert!(hand_text.contains("namespace hand\n  -- keep doc\n  function a()"), "must not double-indent:\n{hand_text}");
    assert!(hand_text.contains("\n  function b()"), "must not double-indent b:\n{hand_text}");
    assert_valid_symbol_map(&hand_proj, "hand.sal", 2);
}

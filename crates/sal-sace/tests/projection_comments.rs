//! Regression tests for comment-preserving `.sal` import, projection, contract stability,
//! and strict round-trip fidelity (top-level items, coalesced namespaces, and `use` declarations).

use sace_engine::{CompatClass, LanguageAdapter};
use sace_model::{ProjectedContainer, Snapshot};
use sal_core::lexer::{count_lines, split_lines};
use sal_sace::{SalAdapter, plan_work_set};
use std::collections::{BTreeMap, BTreeSet};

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
        assert_eq!(sv1.doc, sv2.doc, "{id} extracted doc");
        assert_eq!(sv1.refs, sv2.refs, "{id} refs");
        let parsed = adapter.parse_symbol(&sv2.body).expect("parse_symbol");
        assert!(parsed.ok, "{id} parse_symbol must succeed: {:?}", parsed.syntax_error);
        assert_eq!(parsed.doc.as_deref(), Some(sv2.doc.as_str()), "{id} parse_symbol doc");
        assert_eq!(
            parsed.contract.as_ref().map(|c| c.contract_hash.as_str()),
            Some(sv2.contract.contract_hash.as_str()),
            "{id} parse_symbol contract_hash"
        );
    }
    let all_ids: BTreeSet<String> = snap2.symbols.keys().cloned().collect();
    adapter
        .validate_scoped(&snap2, &all_ids)
        .expect("re-imported snapshot validates with 0 diagnostics");
    let ctr_id = format!("ctr:{path}");
    let proj1 = adapter.project_container(snap1, &ctr_id).expect("project 1");
    let proj2 = adapter.project_container(&snap2, &ctr_id).expect("project 2");
    assert_eq!(proj1.files, proj2.files, "projection text not idempotent");
    assert_eq!(proj1.maps, proj2.maps, "projection maps not idempotent");
}

#[test]
fn top_level_items_with_leading_doc_comments_round_trip_identically() {
    let src = "\
-- Detached module banner (kept, but not part of the doc)

-- Represents a 2D point in integer coordinates.
record Point
  x: Int
  y: Int
end -- trailing comment on end stays with its item
-- Cardinal direction for movement.
-- Used by `step`.
choice Direction
  North
  South
end

-- Moves a point one step in the given direction.
-- Pure and total.
function step(p: Point, dir: Direction) returns Point effects none
do
  match dir
    case North
      return Point(x: p.x, y: p.y + 1)
    case South
      return Point(x: p.x, y: p.y - 1)
  end
end

-- Verifies stepping north increments `y`.
test \"step north\" effects none
do
  let p = step(Point(x: 1, y: 2), Direction::North)
  assert(p.y == 3)
end
";
    let adapter = SalAdapter::new();
    let snap = SalAdapter::import_source("geometry.sal", src).expect("import");

    let point = &snap.symbols["sal:type:Point"];
    assert_eq!(
        point.body.trim_end(),
        "-- Detached module banner (kept, but not part of the doc)\n\n-- Represents a 2D point in integer coordinates.\nrecord Point\n  x: Int\n  y: Int\nend -- trailing comment on end stays with its item"
    );
    assert_eq!(point.doc, "-- Represents a 2D point in integer coordinates.");

    let dir = &snap.symbols["sal:type:Direction"];
    assert!(!dir.body.contains("trailing comment"), "inline comment leaked:\n{}", dir.body);
    assert!(dir.body.starts_with("-- Cardinal direction for movement.\n-- Used by `step`.\nchoice Direction\n"));
    assert_eq!(dir.doc, "-- Cardinal direction for movement.\n-- Used by `step`.");

    let step = &snap.symbols["sal:value:step"];
    assert!(step.body.starts_with("-- Moves a point one step in the given direction.\n-- Pure and total.\nfunction step("));
    assert_eq!(step.doc, "-- Moves a point one step in the given direction.\n-- Pure and total.");

    let test_sym = snap
        .symbols
        .values()
        .find(|sv| sv.kind == "test")
        .expect("test symbol exists");
    assert!(test_sym.body.starts_with("-- Verifies stepping north increments `y`.\ntest \"step north\""));
    assert_eq!(test_sym.doc, "-- Verifies stepping north increments `y`.");

    let projected = adapter
        .project_container(&snap, &"ctr:geometry.sal".to_string())
        .expect("project");
    let text = &projected.files["geometry.sal"];
    assert!(text.contains("-- Represents a 2D point in integer coordinates.\nrecord Point\n"));
    assert!(text.contains("-- Cardinal direction for movement.\n-- Used by `step`.\nchoice Direction\n"));
    assert!(text.contains("-- Moves a point one step in the given direction.\n-- Pure and total.\nfunction step("));
    assert!(text.contains("-- Verifies stepping north increments `y`.\ntest \"step north\""));

    assert_valid_symbol_map(&projected, "geometry.sal", 4);
    assert_round_trip_exact(adapter, "geometry.sal", &snap, text);
}

#[test]
fn namespaced_stdlib_demo_coalesces_with_indented_doc_comments() {
    let src = "\
namespace stdlib.demo
  -- Internal increment helper.
  private function bump(x: Int) returns Int effects none
  do
    return x + 1
  end

  -- Adds one to `x`.
  -- Safe for all small integers.
  public function inc(x: Int) returns Int effects none
  do
    return bump(x)
  end

  -- Adds two to `x` using `inc`.
  public function incTwo(x: Int) returns Int effects none
  do
    return inc(inc(x))
  end

  public function plain(x: Int) returns Int effects none
  do
    return x
  end
end
";
    let adapter = SalAdapter::new();
    let snap = SalAdapter::import_source("stdlib/demo.sal", src).expect("import");
    let projected = adapter
        .project_container(&snap, &"ctr:stdlib/demo.sal".to_string())
        .expect("project");
    let text = &projected.files["stdlib/demo.sal"];

    assert_eq!(
        text.matches("namespace stdlib.demo\n").count(),
        1,
        "must coalesce into ONE namespace block:\n{text}"
    );
    assert!(
        text.contains("namespace stdlib.demo\n  -- Internal increment helper.\n  private function bump("),
        "private function comment must be indented by 2 spaces inside namespace:\n{text}"
    );
    assert!(
        text.contains("\n\n  -- Adds one to `x`.\n  -- Safe for all small integers.\n  public function inc("),
        "multi-line comment must be indented by 2 spaces above inc:\n{text}"
    );
    assert!(
        text.contains("\n\n  -- Adds two to `x` using `inc`.\n  public function incTwo("),
        "comment must be indented by 2 spaces above incTwo:\n{text}"
    );
    assert!(
        text.contains("\n\n  public function plain("),
        "undocumented function remains coalesced:\n{text}"
    );

    assert_valid_symbol_map(&projected, "stdlib/demo.sal", 4);
    assert_round_trip_exact(adapter, "stdlib/demo.sal", &snap, text);
}

#[test]
fn editing_doc_comment_keeps_contract_hash_identical() {
    let v1_src = "\
namespace stdlib.demo
  -- Original doc for `double`.
  public function double(x: Int) returns Int effects none
  do
    return x + x
  end

  public function quadruple(x: Int) returns Int effects none
  do
    return double(double(x))
  end
end
";
    let v2_src = "\
namespace stdlib.demo
  -- Updated doc for `double`.
  -- Now spans two lines and explains the behavior.
  public function double(x: Int) returns Int effects none
  do
    return x + x
  end

  public function quadruple(x: Int) returns Int effects none
  do
    return double(double(x))
  end
end
";
    let v3_src = "\
namespace stdlib.demo
  public function double(x: Int) returns Int effects none
  do
    return x + x
  end

  public function quadruple(x: Int) returns Int effects none
  do
    return double(double(x))
  end
end
";
    let adapter = SalAdapter::new();
    let snap1 = SalAdapter::import_source("demo.sal", v1_src).expect("import v1");
    let snap2 = SalAdapter::import_source("demo.sal", v2_src).expect("import v2");
    let snap3 = SalAdapter::import_source("demo.sal", v3_src).expect("import v3");

    let sym_id = "sal:value:stdlib::demo::double".to_string();
    let s1 = &snap1.symbols[&sym_id];
    let s2 = &snap2.symbols[&sym_id];
    let s3 = &snap3.symbols[&sym_id];

    assert_ne!(s1.body, s2.body, "doc edit must be reflected in stored body");
    assert_ne!(s2.body, s3.body, "doc removal must be reflected in stored body");
    assert_eq!(s1.contract.surface, s2.contract.surface);
    assert_eq!(s1.contract.contract_hash, s2.contract.contract_hash);
    assert_eq!(s1.contract.contract_hash, s3.contract.contract_hash);
    assert_eq!(adapter.classify_compat(&s1.contract, &s2.contract), CompatClass::Identical);
    assert_eq!(adapter.classify_compat(&s1.contract, &s3.contract), CompatClass::Identical);

    let (_, analyzed_contract) = adapter.analyze_symbol(&snap2, s2).expect("analyze_symbol");
    assert_eq!(adapter.classify_compat(&s1.contract, &analyzed_contract), CompatClass::Identical);

    let parsed = adapter.parse_symbol(&s2.body).expect("parse_symbol");
    assert!(parsed.ok);
    assert_eq!(
        parsed.doc.as_deref(),
        Some("-- Updated doc for `double`.\n-- Now spans two lines and explains the behavior.")
    );
    assert_eq!(
        parsed.contract.as_ref().map(|c| c.contract_hash.as_str()),
        Some(s1.contract.contract_hash.as_str())
    );

    // Editing only a doc comment must NOT pull callers into the incremental validation work set.
    let edited: BTreeSet<String> = [sym_id.clone()].into_iter().collect();
    let work_set = plan_work_set(&snap1, &snap2, &edited);
    assert_eq!(work_set, edited, "doc comment edit must not invalidate callers");
}

#[test]
fn use_declarations_and_doc_comments_round_trip_cleanly() {
    let lib_src = "\
namespace stdlib.math
  -- Computes the square of `n`.
  public function square(n: Int) returns Int effects none
  do
    return n * n
  end
end
";
    let app_src = "\
-- Bring stdlib math helpers into scope.
use stdlib::math
-- Aliased math access for explicit call sites.
use stdlib::math as m

-- Computes `a^2 + b^2`.
function sumSquares(a: Int, b: Int) returns Int effects none
do
  return square(a) + m::square(b)
end

namespace app.runner
  -- Local alias inside a namespace.
  use stdlib::math as math

  -- Runs the square calculation on 3.
  public function run() returns Int effects none
  do
    return math::square(3)
  end
end
";
    let mut files = BTreeMap::new();
    files.insert("stdlib/math.sal".to_string(), lib_src.to_string());
    files.insert("app/main.sal".to_string(), app_src.to_string());

    let adapter = SalAdapter::new();
    let snap1 = SalAdapter::import_map(&files).expect("import multi-file snapshot");

    let ctr_id = "ctr:app/main.sal".to_string();
    let proj1 = adapter.project_container(&snap1, &ctr_id).expect("project app/main.sal");
    let text1 = &proj1.files["app/main.sal"];

    assert!(
        text1.starts_with(
            "-- Bring stdlib math helpers into scope.\nuse stdlib::math\n-- Aliased math access for explicit call sites.\nuse stdlib::math as m\n\n-- Computes `a^2 + b^2`.\nfunction sumSquares("
        ),
        "top-level use comments and function comment must be preserved:\n{text1}"
    );
    assert_eq!(text1.matches("namespace app.runner\n").count(), 1, "{text1}");
    assert!(
        text1.contains(
            "namespace app.runner\n  -- Local alias inside a namespace.\n  use stdlib::math as math\n\n  -- Runs the square calculation on 3.\n  public function run("
        ),
        "namespaced use + function comments must coalesce cleanly:\n{text1}"
    );
    assert_valid_symbol_map(&proj1, "app/main.sal", 5);

    // Full multi-file round-trip + scoped validation across both containers.
    let mut files2 = BTreeMap::new();
    let lib_proj = adapter
        .project_container(&snap1, &"ctr:stdlib/math.sal".to_string())
        .expect("project stdlib/math.sal");
    files2.insert("stdlib/math.sal".to_string(), lib_proj.files["stdlib/math.sal"].clone());
    files2.insert("app/main.sal".to_string(), text1.clone());

    let snap2 = SalAdapter::import_map(&files2).expect("re-import projected files");
    let all_ids: BTreeSet<String> = snap2.symbols.keys().cloned().collect();
    adapter
        .validate_scoped(&snap2, &all_ids)
        .expect("re-imported multi-file snapshot validates cleanly");

    let proj2 = adapter.project_container(&snap2, &ctr_id).expect("project 2");
    assert_eq!(proj1.files, proj2.files, "app/main.sal projection not idempotent");
    assert_eq!(proj1.maps, proj2.maps, "app/main.sal maps not idempotent");
}

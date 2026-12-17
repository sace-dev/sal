//! Phase 2 Milestone 1A tests: workspace manifests (`sal.manifest.json`), local dependency
//! namespace resolution & integrity checks, local `extract_module_contracts` target-compatibility
//! rejection, path-traversal hardening, and structured symbol-span diagnostics.

#[path = "p2_manifest/audit.rs"]
mod audit;

mod common;

use common::{TempDir, output_text, sal};
use serde_json::Value;

const MATH_DEP: &str = "\
function double(x: Int) returns Int
  return x + x
end
";

const PREFIXED_DEP: &str = "\
namespace acme.util
  public function addOne(x: Int) returns Int
    return x + 1
  end
end
";

const APP_MAIN: &str = "\
use math

public function entry(x: Int) returns Int
  return acme::util::addOne(double(x))
end

test \"manifest deps compute\" effects none
  assertEq(entry(20), 41)
end

law entry_is_odd_plus_one(x: Int32)
  requires x >= 0 and x <= 1000
  ensures entry(x as Int) == (x as Int) * 2 + 1
end
";

fn write_valid_workspace(tag: &str) -> TempDir {
    let dir = TempDir::new(tag);
    dir.write("deps/math/lib.sal", MATH_DEP);
    dir.write("deps/util/sal.manifest.json", r#"{"name":"util","sources":["src"]}"#);
    dir.write("deps/util/src/util.sal", PREFIXED_DEP);
    dir.write("src/main.sal", APP_MAIN);
    dir.write(
        "sal.manifest.json",
        r#"{
  "name": "demo_app",
  "version": "1.2.3",
  "sources": ["src/main.sal"],
  "targets": ["native", "wasm"],
  "entries": ["entry"],
  "link_flags": ["-lm"],
  "dependencies": {
    "math": { "path": "deps/math/lib.sal" },
    "acme.util": { "path": "deps/util" }
  }
}"#,
    );
    dir
}

#[test]
fn manifest_check_run_test_prove_and_build_work_end_to_end() {
    let dir = write_valid_workspace("p2_e2e");
    let root = dir.path();

    // Explicit --manifest <file>
    let check = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let check_txt = output_text(&check);
    assert!(check.status.success(), "{check_txt}");
    assert!(check_txt.contains("OK `demo_app@1.2.3`"), "{check_txt}");

    // Auto-discovery when passing a directory containing sal.manifest.json
    let auto = sal(root, &["check", "."]);
    let auto_txt = output_text(&auto);
    assert!(auto.status.success(), "{auto_txt}");
    assert!(auto_txt.contains("verified"), "{auto_txt}");

    // sal run with --manifest
    let run = sal(root, &["run", "--manifest", "sal.manifest.json", "entry", "20"]);
    let run_txt = output_text(&run);
    assert!(run.status.success(), "{run_txt}");
    assert!(run_txt.contains("= 41"), "{run_txt}");

    // sal test with --manifest
    let test = sal(root, &["test", "--manifest", "sal.manifest.json"]);
    let test_txt = output_text(&test);
    assert!(test.status.success(), "{test_txt}");
    assert!(test_txt.contains("manifest deps compute"), "{test_txt}");

    // sal prove with --manifest
    let prove = sal(root, &["prove", "--solver", "rust", "--no-cache", "--manifest", "sal.manifest.json"]);
    let prove_txt = output_text(&prove);
    assert!(prove.status.success(), "{prove_txt}");

    // sal build native uses manifest entries and link_flags
    let native = sal(root, &["build", "--target", "native", "--manifest", ".", "-o", "app.o"]);
    let native_txt = output_text(&native);
    assert!(native.status.success(), "{native_txt}");
    assert!(root.join("app.o").is_file());
    assert!(native_txt.contains("-lm"), "{native_txt}");

    // sal build wasm succeeds for pure dependencies
    let wasm = sal(root, &["build", "--target", "wasm", "--manifest", "sal.manifest.json", "-o", "app.wasm"]);
    let wasm_txt = output_text(&wasm);
    assert!(wasm.status.success(), "{wasm_txt}");
    assert!(root.join("app.wasm").is_file() && root.join("app.wasm.mjs").is_file());
}

#[test]
fn dependency_sha256_and_content_key_verification() {
    let dir = TempDir::new("p2_hashes");
    let root = dir.path();
    dir.write("deps/math.sal", MATH_DEP);
    dir.write("src/main.sal", "public function f(x: Int) returns Int\n  return math::double(x)\nend\n");

    // Trigger mismatch first to verify both rejection and exact reported digest format
    let bad_hex = "0".repeat(64);
    dir.write(
        "sal.manifest.json",
        &format!(
            r#"{{"name":"h","sources":["src/main.sal"],"dependencies":{{"math":{{"path":"deps/math.sal","sha256":"{bad_hex}"}}}}}}"#
        ),
    );
    let out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let txt = output_text(&out);
    assert!(!out.status.success(), "wrong sha256 must fail: {txt}");
    assert!(txt.contains("sha256 mismatch"), "{txt}");

    // Verify our pure-Rust SHA-256 matches the exact FIPS 180-4 reference digest for MATH_DEP
    let actual_sha = txt.split("actual `").nth(1).and_then(|s| s.split('`').next()).expect("actual sha256");
    assert_eq!(actual_sha, "cb00b7fa79b395adc29d1f0b51ade6133370f1b596d7858f156b81d3a6ff42d8");

    // Same for content_key mismatch -> extract actual content_key -> verify both together pass
    dir.write(
        "sal.manifest.json",
        &format!(
            r#"{{"name":"h","sources":["src/main.sal"],"dependencies":{{"math":{{"path":"deps/math.sal","sha256":"sha256:{actual_sha}","content_key":"{bad_hex}"}}}}}}"#
        ),
    );
    let out2 = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let txt2 = output_text(&out2);
    assert!(!out2.status.success(), "wrong content_key must fail: {txt2}");
    assert!(txt2.contains("content_key mismatch"), "{txt2}");
    let actual_key = txt2.split("actual `").nth(1).and_then(|s| s.split('`').next()).expect("actual content_key");
    assert_eq!(actual_key.len(), 64);

    dir.write(
        "sal.manifest.json",
        &format!(
            r#"{{"name":"h","sources":["src/main.sal"],"dependencies":{{"math":{{"path":"deps/math.sal","sha256":"sha256:{actual_sha}","content_key":"{actual_key}"}}}}}}"#
        ),
    );
    let ok = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let ok_txt = output_text(&ok);
    assert!(ok.status.success(), "valid sha256 + content_key must pass: {ok_txt}");
}

#[test]
fn wasm_build_and_check_reject_incompatible_dependencies_via_local_contracts() {
    let cases = [
        (
            "io_dep",
            "public function logValue(x: Int) returns Int effects [io]\n  return x\nend\n",
            "public function runIt(x: Int) returns Int effects [io]\n  return host::logValue(x)\nend\n",
            "host::logValue",
            "UsesEffect(io)",
        ),
        (
            "net_dep",
            "public function fetchCode(x: Int) returns Int effects [net]\n  return x\nend\n",
            "public function runIt(x: Int) returns Int effects [net]\n  return host::fetchCode(x)\nend\n",
            "host::fetchCode",
            "UsesEffect(net)",
        ),
        (
            "ffi_dep",
            "extern function c_probe(x: Int) returns Int effects [ffi]\n",
            "public function runIt(x: Int) returns Int effects [ffi]\n  return host::c_probe(x)\nend\n",
            "host::c_probe",
            "UsesExternFn",
        ),
    ];

    for (tag, dep_src, app_src, expected_sym, expected_reason) in cases {
        let dir = TempDir::new(tag);
        let root = dir.path();
        dir.write("deps/host.sal", dep_src);
        dir.write("src/app.sal", app_src);

        // Manifest without targets: `sal check` passes, but `sal build --target wasm` rejects!
        dir.write(
            "sal.manifest.json",
            r#"{"name":"app","sources":["src/app.sal"],"dependencies":{"host":{"path":"deps/host.sal"}}}"#,
        );
        let check = sal(root, &["check", "--manifest", "sal.manifest.json"]);
        assert!(check.status.success(), "{tag} check should pass: {}", output_text(&check));

        let wasm = sal(root, &["build", "--target", "wasm", "--manifest", "sal.manifest.json", "-o", "out.wasm"]);
        let wasm_txt = output_text(&wasm);
        assert!(!wasm.status.success(), "{tag} wasm build must fail: {wasm_txt}");
        assert!(wasm_txt.contains(expected_sym), "{tag} missing symbol `{expected_sym}` in: {wasm_txt}");
        assert!(wasm_txt.contains(expected_reason), "{tag} missing reason `{expected_reason}` in: {wasm_txt}");
        assert!(!root.join("out.wasm").exists(), "{tag} must not emit wasm artifact on rejection");

        // Publisher falsely claiming `"targets": ["wasm"]` is rejected locally even on `sal check`!
        dir.write(
            "sal.manifest.json",
            r#"{"name":"app","sources":["src/app.sal"],"targets":["wasm"],"dependencies":{"host":{"path":"deps/host.sal"}}}"#,
        );
        let false_claim = sal(root, &["check", "--manifest", "sal.manifest.json"]);
        let false_txt = output_text(&false_claim);
        assert!(!false_claim.status.success(), "{tag} false wasm target claim must fail: {false_txt}");
        assert!(false_txt.contains(expected_sym) && false_txt.contains(expected_reason), "{false_txt}");
    }
}

/// WASM links the linear-memory heap runtime: a `List`-using dependency passes a `"targets":
/// ["wasm"]` claim and builds a `.wasm` artifact.
#[test]
fn wasm_build_and_check_accept_heap_runtime_dependencies() {
    let dir = TempDir::new("heap_dep");
    let root = dir.path();
    dir.write("deps/host.sal", "public function count(xs: List<Int>) returns Int\n  return listLength(xs)\nend\n");
    dir.write("src/app.sal", "public function runIt(xs: List<Int>) returns Int\n  return host::count(xs)\nend\n");
    dir.write(
        "sal.manifest.json",
        r#"{"name":"app","sources":["src/app.sal"],"targets":["wasm"],"dependencies":{"host":{"path":"deps/host.sal"}}}"#,
    );
    let check = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    assert!(check.status.success(), "heap_dep wasm claim must pass: {}", output_text(&check));
    let wasm = sal(root, &["build", "--target", "wasm", "--manifest", "sal.manifest.json", "-o", "out.wasm"]);
    assert!(wasm.status.success(), "heap_dep wasm build must succeed: {}", output_text(&wasm));
    assert!(root.join("out.wasm").is_file());
}

#[test]
fn malformed_manifests_and_path_traversal_are_rejected() {
    let dir = TempDir::new("p2_malformed");
    let root = dir.path();
    dir.write("outside.sal", MATH_DEP);
    dir.write("pkg/src/ok.sal", MATH_DEP);

    let bad_cases = [
        ("invalid_json", "{not valid json", "invalid manifest JSON"),
        ("missing_name", r#"{"sources":["src/ok.sal"]}"#, "missing valid non-empty string field `name`"),
        ("missing_sources", r#"{"name":"x"}"#, "missing required field `sources`"),
        ("unknown_field", r#"{"name":"x","sources":["src/ok.sal"],"bogus":1}"#, "unknown manifest field `bogus`"),
        ("unknown_target", r#"{"name":"x","sources":["src/ok.sal"],"targets":["quantum"]}"#, "unknown manifest target `quantum`"),
        ("reserved_stdlib_ns", r#"{"name":"x","sources":["src/ok.sal"],"dependencies":{"stdlib.fake":{"path":"src/ok.sal"}}}"#, "reserved `stdlib`"),
        ("source_traversal", r#"{"name":"x","sources":["../outside.sal"]}"#, "path traversal"),
        ("dep_traversal", r#"{"name":"x","sources":["src/ok.sal"],"dependencies":{"evil":{"path":"../outside.sal"}}}"#, "path traversal"),
        ("abs_source", r#"{"name":"x","sources":["/etc/passwd"]}"#, "escapes workspace root"),
        ("bad_dep_field", r#"{"name":"x","sources":["src/ok.sal"],"dependencies":{"m":{"path":"src/ok.sal","extra":true}}}"#, "unknown field `extra`"),
    ];

    for (label, json, needle) in bad_cases {
        dir.write("pkg/sal.manifest.json", json);
        let out = sal(root, &["check", "--manifest", "pkg/sal.manifest.json"]);
        let txt = output_text(&out);
        assert!(!out.status.success(), "{label} must fail: {txt}");
        assert!(txt.contains(needle), "{label} expected `{needle}` in: {txt}");
    }

    #[cfg(unix)]
    {
        std::os::unix::fs::symlink(root.join("outside.sal"), root.join("pkg/src/link.sal")).expect("symlink");
        dir.write("pkg/sal.manifest.json", r#"{"name":"x","sources":["src/link.sal"]}"#);
        let out = sal(root, &["check", "--manifest", "pkg/sal.manifest.json"]);
        let txt = output_text(&out);
        assert!(!out.status.success(), "symlink escape must fail: {txt}");
        assert!(txt.contains("symbolic links are not allowed"), "{txt}");
    }
}

#[test]
fn symbol_span_diagnostics_json_and_text_formats() {
    let dir = TempDir::new("p2_diags");
    let root = dir.path();

    // 1. Type error with known symbol name
    let type_err = dir.write(
        "type_err.sal",
        "function broken(n: Int) returns Int\n  -- comment\n  return true\nend\n",
    );
    let json_out = sal(root, &["check", "--diag-format=json", "type_err.sal"]);
    assert!(!json_out.status.success());
    let parsed: Value = serde_json::from_str(&String::from_utf8_lossy(&json_out.stderr)).expect("valid json diag");
    let diags = parsed["diagnostics"].as_array().expect("diagnostics array");
    assert_eq!(diags.len(), 1, "{parsed}");
    assert!(diags[0]["file"].as_str().is_some_and(|f| f.ends_with("type_err.sal")), "{parsed}");
    assert_eq!(diags[0]["line"].as_u64(), Some(3), "{parsed}");
    assert!(diags[0]["col"].as_u64().is_some_and(|c| c >= 1), "{parsed}");
    assert_eq!(diags[0]["symbol"].as_str(), Some("broken"), "{parsed}");
    assert!(!diags[0]["message"].as_str().unwrap_or("").is_empty(), "{parsed}");

    // Default text format stays backwards compatible
    let text_out = sal(root, &["check", type_err.to_str().expect("utf8")]);
    let text_err = String::from_utf8_lossy(&text_out.stderr);
    assert!(!text_out.status.success());
    assert!(text_err.contains("type_err.sal:3:") && text_err.contains("[broken]"), "{text_err}");

    // 2. Parse error emits JSON diagnostic with null symbol
    dir.write("parse_err.sal", "function unfinished() returns Int\n  return 1\n");
    let parse_out = sal(root, &["check", "--diag-format", "json", "parse_err.sal"]);
    assert!(!parse_out.status.success());
    let parse_json: Value = serde_json::from_str(&String::from_utf8_lossy(&parse_out.stderr)).expect("valid parse json");
    let pdiag = &parse_json["diagnostics"][0];
    assert!(pdiag["file"].as_str().is_some_and(|f| f.ends_with("parse_err.sal")));
    assert!(pdiag["symbol"].is_null(), "{parse_json}");
    assert!(pdiag["message"].as_str().is_some_and(|m| m.contains("parse error")), "{parse_json}");

    // 3. Dependency target-incompatibility emits JSON diagnostic naming dep symbol and file span
    dir.write("deps/io.sal", "public function ping(x: Int) returns Int effects [io]\n  return x\nend\n");
    dir.write("src/ok.sal", "public function go(x: Int) returns Int effects [io]\n  return io_pkg::ping(x)\nend\n");
    dir.write(
        "sal.manifest.json",
        r#"{"name":"d","sources":["src/ok.sal"],"dependencies":{"io_pkg":{"path":"deps/io.sal"}}}"#,
    );
    let dep_out = sal(root, &["build", "--target", "wasm", "--diag-format=json", "--manifest", "sal.manifest.json", "-o", "x.wasm"]);
    assert!(!dep_out.status.success());
    let dep_json: Value = serde_json::from_str(&String::from_utf8_lossy(&dep_out.stderr)).expect("valid dep json");
    let d0 = &dep_json["diagnostics"][0];
    assert!(d0["file"].as_str().is_some_and(|f| f.ends_with("io.sal")), "{dep_json}");
    assert_eq!(d0["line"].as_u64(), Some(1), "{dep_json}");
    assert_eq!(d0["symbol"].as_str(), Some("io_pkg::ping"), "{dep_json}");
    assert!(d0["message"].as_str().is_some_and(|m| m.contains("UsesEffect(io)")), "{dep_json}");
}

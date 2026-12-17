//! Adversarial audit regression tests for Phase 2 workspace manifests & CLI target verification
//! (C2, H1, M1, M2, M3, L1).

use super::common::{TempDir, output_text, sal};
use super::MATH_DEP;

#[test]
fn c2_target_override_dep_compat_evaluates_selected_target_body() {
    // 1. Bypass attempt: pure `default` body, WASM-incompatible `target(wasm)` override calling an
    //    `io`-effect helper (hosted I/O stays native-only) that is unreachable on `default`.
    let dir = TempDir::new("p2_c2_bypass");
    let root = dir.path();
    dir.write(
        "deps/sneaky.sal",
        "\
function ioHelper(x: Int) returns Int effects [io]
  return x + 2
end

public function compute(x: Int) returns Int effects [io]
  default
    return x + 1
  target(wasm)
    return ioHelper(x)
end
",
    );
    dir.write(
        "src/app.sal",
        "public function entry(x: Int) returns Int effects [io]\n  return sneaky::compute(x)\nend\n",
    );
    dir.write(
        "sal.manifest.json",
        r#"{"name":"c2_app","sources":["src/app.sal"],"entries":["entry"],"dependencies":{"sneaky":{"path":"deps/sneaky.sal"}}}"#,
    );

    let check_ok = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    assert!(check_ok.status.success(), "native/unrestricted check should pass: {}", output_text(&check_ok));

    let wasm_rej = sal(root, &["build", "--target", "wasm", "--manifest", "sal.manifest.json", "-o", "app.wasm"]);
    let wasm_txt = output_text(&wasm_rej);
    assert!(!wasm_rej.status.success(), "target(wasm) override using `io` must be rejected: {wasm_txt}");
    assert!(wasm_txt.contains("UsesEffect(io)"), "{wasm_txt}");
    assert!(!root.join("app.wasm").exists());

    // 2. Inverse: `default` uses `String`, `target(wasm)` is pure `Int` -> WASM build succeeds!
    let dir2 = TempDir::new("p2_c2_pure_wasm");
    let root2 = dir2.path();
    dir2.write(
        "deps/clean.sal",
        "\
function nativeOnly(x: Int) returns Int
  let s = \"native\"
  return stringLength(s) + x
end

public function compute(x: Int) returns Int
  default
    return nativeOnly(x)
  target(wasm)
    return x + 1
end
",
    );
    dir2.write(
        "src/app.sal",
        "public function entry(x: Int) returns Int\n  return clean::compute(x)\nend\n",
    );
    dir2.write(
        "sal.manifest.json",
        r#"{"name":"c2_ok","sources":["src/app.sal"],"targets":["wasm"],"entries":["entry"],"dependencies":{"clean":{"path":"deps/clean.sal"}}}"#,
    );
    let wasm_ok = sal(root2, &["build", "--target", "wasm", "--manifest", "sal.manifest.json", "-o", "ok.wasm"]);
    let wasm_ok_txt = output_text(&wasm_ok);
    assert!(wasm_ok.status.success(), "pure target(wasm) override must succeed: {wasm_ok_txt}");
    assert!(root2.join("ok.wasm").is_file());
}

#[test]
fn m1_manifest_link_flags_enforces_strict_cli_rules() {
    let dir = TempDir::new("p2_m1_links");
    let root = dir.path();
    dir.write("outside.a", "fake-outside-archive");
    dir.write("pkg/src/main.sal", "public function entry(x: Int) returns Int\n  return x + 1\nend\n");
    dir.write("pkg/libs/stub.a", "!<arch>\n");

    let bad_flags = [
        r#""-Wl,--rpath=/tmp""#,
        r#""--export-dynamic""#,
        r#""-L/tmp""#,
        r#""-lm\n""#,
        r#""-l-bad""#,
        r#""/usr/lib/libm.a""#,
        r#""../outside.a""#,
        r#""src/main.sal""#,
    ];
    for flag in bad_flags {
        dir.write(
            "pkg/sal.manifest.json",
            &format!(r#"{{"name":"lf","sources":["src/main.sal"],"link_flags":[{flag}]}}"#),
        );
        let out = sal(root, &["check", "--manifest", "pkg/sal.manifest.json"]);
        let txt = output_text(&out);
        assert!(!out.status.success(), "disallowed link_flag {flag} must fail: {txt}");
    }

    // Valid `-l<name>` and workspace-contained archive path pass
    dir.write(
        "pkg/sal.manifest.json",
        r#"{"name":"lf","sources":["src/main.sal"],"link_flags":["-lm","libs/stub.a"]}"#,
    );
    let ok = sal(root, &["check", "--manifest", "pkg/sal.manifest.json"]);
    assert!(ok.status.success(), "valid link_flags must pass: {}", output_text(&ok));
}

#[test]
fn m2_manifest_rejects_duplicate_json_keys_and_canonical_ns_collisions() {
    let dir = TempDir::new("p2_m2_dups");
    let root = dir.path();
    dir.write("deps/a.sal", MATH_DEP);
    dir.write("deps/b.sal", MATH_DEP);
    dir.write("src/main.sal", "public function entry(x: Int) returns Int\n  return acme::util::double(x)\nend\n");

    let dup_cases = [
        ("dup_root", r#"{"name":"a","name":"b","sources":["src/main.sal"]}"#, "duplicate JSON key"),
        ("dup_unicode_escape", r#"{"name":"a","nam\u0065":"b","sources":["src/main.sal"]}"#, "duplicate JSON key"),
        ("dup_deps", r#"{"name":"a","sources":["src/main.sal"],"dependencies":{"acme.util":{"path":"deps/a.sal"},"acme.util":{"path":"deps/b.sal"}}}"#, "duplicate JSON key"),
        ("dup_dep_field", r#"{"name":"a","sources":["src/main.sal"],"dependencies":{"acme.util":{"path":"deps/a.sal","path":"deps/b.sal"}}}"#, "duplicate JSON key"),
        ("ns_collision", r#"{"name":"a","sources":["src/main.sal"],"dependencies":{"acme.util":{"path":"deps/a.sal"},"acme::util":{"path":"deps/b.sal"}}}"#, "duplicate dependency namespace"),
    ];
    for (label, json, needle) in dup_cases {
        dir.write("sal.manifest.json", json);
        let out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
        let txt = output_text(&out);
        assert!(!out.status.success(), "{label} must fail: {txt}");
        assert!(txt.contains(needle), "{label} expected `{needle}` in: {txt}");
    }

    // Canonical namespace produces identical content_key for `acme.util` and `acme::util`
    let bad_hex = "0".repeat(64);
    dir.write(
        "sal.manifest.json",
        &format!(r#"{{"name":"a","sources":["src/main.sal"],"dependencies":{{"acme.util":{{"path":"deps/a.sal","content_key":"{bad_hex}"}}}}}}"#),
    );
    let out_dot = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let txt_dot = output_text(&out_dot);
    let key_dot = txt_dot.split("actual `").nth(1).and_then(|s| s.split('`').next()).expect("dot key");

    dir.write(
        "sal.manifest.json",
        &format!(r#"{{"name":"a","sources":["src/main.sal"],"dependencies":{{"acme::util":{{"path":"deps/a.sal","content_key":"{key_dot}"}}}}}}"#),
    );
    let out_colon = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    assert!(out_colon.status.success(), "canonical content_key must match across `.` and `::`: {}", output_text(&out_colon));
}

#[test]
fn m3_and_h1_symlink_manifest_nested_deps_empty_sources_backslash_and_size_cap() {
    let dir = TempDir::new("p2_m3_h1");
    let root = dir.path();
    dir.write("src/main.sal", "public function entry(x: Int) returns Int\n  return x\nend\n");
    dir.write("deps/nested/src/a.sal", MATH_DEP);
    dir.write("deps/nested/sub.sal", MATH_DEP);
    dir.write(
        "deps/nested/sal.manifest.json",
        r#"{"name":"nested","sources":["src/a.sal"],"dependencies":{"sub":{"path":"sub.sal"}}}"#,
    );

    // Nested dependency declaring transitive dependencies is rejected
    dir.write(
        "sal.manifest.json",
        r#"{"name":"top","sources":["src/main.sal"],"dependencies":{"nested":{"path":"deps/nested"}}}"#,
    );
    let nested_out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let nested_txt = output_text(&nested_out);
    assert!(!nested_out.status.success(), "nested transitive deps must fail: {nested_txt}");
    assert!(nested_txt.contains("transitive dependencies"), "{nested_txt}");

    // Empty `sources: []` is rejected
    dir.write("sal.manifest.json", r#"{"name":"empty","sources":[]}"#);
    let empty_out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    assert!(!empty_out.status.success(), "empty sources must fail: {}", output_text(&empty_out));

    // Backslash in manifest source path is rejected
    dir.write("sal.manifest.json", r#"{"name":"bs","sources":["src\\main.sal"]}"#);
    let bs_out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    assert!(!bs_out.status.success(), "backslash path must fail: {}", output_text(&bs_out));

    // H1: Oversized manifest (> 1 MiB) is rejected
    let big = format!(r#"{{"name":"big","sources":["src/main.sal"]}}{}"#, " ".repeat(1024 * 1024 + 32));
    dir.write("sal.manifest.json", &big);
    let big_out = sal(root, &["check", "--manifest", "sal.manifest.json"]);
    let big_txt = output_text(&big_out);
    assert!(!big_out.status.success(), "oversized manifest must fail: {big_txt}");
    assert!(big_txt.contains("limit"), "{big_txt}");

    // M3: Symlinked sal.manifest.json in auto-discovered dir fails closed (no silent fallback)
    #[cfg(unix)]
    {
        dir.write("real_manifest.json", r#"{"name":"real","sources":["ok.sal"]}"#);
        dir.write("autodir/ok.sal", "public function ok(x: Int) returns Int\n  return x\nend\n");
        std::os::unix::fs::symlink(root.join("real_manifest.json"), root.join("autodir/sal.manifest.json")).expect("symlink");
        let sym_out = sal(root, &["check", "autodir"]);
        let sym_txt = output_text(&sym_out);
        assert!(!sym_out.status.success(), "symlinked manifest in dir must fail closed: {sym_txt}");
        assert!(sym_txt.contains("regular file"), "{sym_txt}");
    }
}

#[test]
fn l1_emit_llvm_applies_manifest_entries_and_prove_reports_skipped_laws() {
    let dir = TempDir::new("p2_l1");
    let root = dir.path();
    dir.write(
        "src/app.sal",
        "\
public function keepMe(x: Int) returns Int
  return x + 1
end

public function unusedFn(x: Int) returns Int
  return x + 99
end

law unselectedLaw(x: Int32)
  requires x >= 0 and x <= 100
  ensures unusedFn(x as Int) == (x as Int) + 99
end
",
    );
    dir.write(
        "sal.manifest.json",
        r#"{"name":"l1","sources":["src/app.sal"],"entries":["keepMe"]}"#,
    );

    let llvm = sal(root, &["emit", "llvm", "--manifest", "sal.manifest.json"]);
    let llvm_txt = output_text(&llvm);
    assert!(llvm.status.success(), "emit llvm must succeed: {llvm_txt}");
    assert!(llvm_txt.contains("keepMe"), "{llvm_txt}");
    assert!(!llvm_txt.contains("unusedFn"), "manifest entries must tree-shake unusedFn: {llvm_txt}");

    let prove = sal(root, &["prove", "--solver", "rust", "--no-cache", "--manifest", "sal.manifest.json"]);
    let prove_txt = output_text(&prove);
    assert!(prove.status.success(), "prove must succeed: {prove_txt}");
    assert!(
        prove_txt.contains("skipped 1 law(s)") && prove_txt.contains("unselectedLaw"),
        "prove must report skipped laws for manifest entries: {prove_txt}"
    );
}

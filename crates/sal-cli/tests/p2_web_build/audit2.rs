//! Blind Audit 2/2 regressions for `sal build --target web`: output-directory safety and staged
//! swaps (C1, M3), `<base href>` + absolute URLs + `.sal-root` (C2, H1, M6, M2), app-hook default
//! entries under `--stdlib` (H3), lazy chunks compiled in the app context (M1), contained runtime
//! discovery (M4, M5), and host-independent labels / case-insensitive names (L1, L2).

use super::common::{TempDir, output_text, sal};
use super::{APP_SAL, assert_rejected, assert_wasm, build_manifest, global_count, manifest_workspace, read_json};
use std::fs;
use std::path::{Path, PathBuf};

const RUNTIME_APP: &str = "export async function mountSalApp() { return 'custom'; }\n";

const HOOKS_SAL: &str = "function salAppInit() returns Int\n effects none\ndo\n return 7\nend\n\
function salAppEvent(kind: Int) returns Int\n effects none\ndo\n return kind + 1\nend\n";

const MATH_DEP: &str = "function double(x: Int) returns Int\n return x + x\nend\n";
const CORE_SAL: &str = "namespace app.core\n public function triple(x: Int) returns Int\n  return x * 3\n end\nend\n";

const GAME_SAL: &str = "use math\nuse app::core\n\
function step(x: Int) returns Int\n effects none\ndo\n return double(x) + triple(1)\nend\n\
function dropMe(x: Int) returns Int\n effects none\ndo\n return x - 1\nend\n";

const HASH_SAL: &str = "use stdlib::hash\nfunction prime() returns UInt64\n effects none\ndo\n return xxhPrime1()\nend\n";

fn stdlib_flag() -> String {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../stdlib");
    format!("--stdlib={}", dir.canonicalize().expect("repo stdlib").display())
}

fn web(dir: &Path, extra: &[&str]) -> (bool, String) {
    let mut args = vec!["build", "--target", "web"];
    args.extend_from_slice(extra);
    let out = sal(dir, &args);
    (out.status.success(), output_text(&out))
}

/// No `.sal-web-staging-*` / `.sal-web-previous-*` directory is left in `dir`.
fn assert_no_leftovers(dir: &Path) {
    let left: Vec<PathBuf> = fs::read_dir(dir).expect("read dir").filter_map(Result::ok).map(|e| e.path()).filter(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(".sal-web-"))).collect();
    assert!(left.is_empty(), "leftover staging directories: {left:?}");
}

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

#[test]
fn output_dir_that_is_or_contains_the_workspace_is_rejected_before_writing() {
    let tmp = manifest_workspace("web_out_root", r#"{"assets": ["logo.txt"], "runtime_dir": "runtime_dir"}"#);
    tmp.write("logo.txt", "LOGO-BYTES\n");
    tmp.write("runtime_dir/app.mjs", RUNTIME_APP);
    for out_dir in [".", "./", "src/..", ".."] {
        let (ok, text) = web(tmp.path(), &["--manifest", "sal.manifest.json", "-o", out_dir]);
        assert!(!ok && text.contains("is or contains the input"), "-o {out_dir} must be rejected: {text}");
        assert_eq!(read(&tmp.path().join("logo.txt")), "LOGO-BYTES\n", "-o {out_dir} truncated an asset");
        assert_eq!(read(&tmp.path().join("runtime_dir/app.mjs")), RUNTIME_APP, "-o {out_dir} truncated the runtime");
        assert_eq!(read(&tmp.path().join("src/main.sal")), APP_SAL);
        assert!(!tmp.path().join("index.html").exists() && !tmp.path().join("app.wasm").exists(), "-o {out_dir} wrote output");
        assert_no_leftovers(tmp.path());
    }
    let (ok, text) = web(tmp.path(), &["--manifest", "sal.manifest.json", "-o", "runtime_dir"]);
    assert!(!ok && text.contains("is or contains the input"), "{text}");
    assert_eq!(read(&tmp.path().join("runtime_dir/app.mjs")), RUNTIME_APP);
    let single = TempDir::new("web_out_single");
    single.write("app.sal", APP_SAL);
    let (ok, text) = web(single.path(), &["app.sal", "-o", "."]);
    assert!(!ok && text.contains("is or contains the input"), "{text}");
    assert_eq!(read(&single.path().join("app.sal")), APP_SAL);
    assert!(!single.path().join("index.html").exists());
}

#[test]
fn failed_staging_leaves_no_partial_output_and_keeps_the_previous_bundle() {
    let tmp = manifest_workspace("web_stage_fail", r#"{"runtime_dir": "rt", "chunks": {"mini_game": {"source": "islands/mini_game.sal", "entries": ["score"]}}}"#);
    tmp.write("rt/app.mjs", RUNTIME_APP);
    let broken = tmp.path().join("rt/broken.mjs");
    fs::create_dir_all(&broken).expect("broken runtime entry");
    let out = build_manifest(&tmp);
    assert!(!out.status.success() && output_text(&out).contains("must be a regular file"), "{}", output_text(&out));
    assert!(!tmp.path().join("dist").exists(), "a failed build must leave no partial output");
    assert_no_leftovers(tmp.path());

    fs::remove_dir(&broken).expect("fix runtime");
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    let dist = tmp.path().join("dist");
    let before: Vec<Vec<u8>> = ["index.html", "web-manifest.json", "app.wasm", "chunks/mini_game.wasm"].iter().map(|f| fs::read(dist.join(f)).expect("bundle file")).collect();
    fs::create_dir_all(&broken).expect("break runtime again");
    tmp.write("data/info.json", "{\"level\": 4}\n");
    let out = build_manifest(&tmp);
    assert!(!out.status.success(), "{}", output_text(&out));
    let after: Vec<Vec<u8>> = ["index.html", "web-manifest.json", "app.wasm", "chunks/mini_game.wasm"].iter().map(|f| fs::read(dist.join(f)).expect("bundle file")).collect();
    assert_eq!(before, after, "a failed rebuild must keep the previous bundle intact");
    assert_no_leftovers(tmp.path());
}

#[test]
fn rebuild_replaces_stale_bundle_files_but_never_foreign_directories() {
    let tmp = manifest_workspace("web_rebuild", r#"{"chunks": {"mini_game": {"source": "islands/mini_game.sal", "entries": ["score"]}}}"#);
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    let dist = tmp.path().join("dist");
    tmp.write("dist/chunks/old.wasm", "stale");
    tmp.write("dist/stale.txt", "stale");
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    assert!(!dist.join("chunks/old.wasm").exists() && !dist.join("stale.txt").exists(), "stale files must be removed");
    assert!(dist.join("chunks/mini_game.wasm").is_file() && dist.join("index.html").is_file());
    assert_no_leftovers(tmp.path());
    tmp.write("other/keep.txt", "keep");
    let (ok, text) = web(tmp.path(), &["--manifest", "sal.manifest.json", "-o", "other"]);
    assert!(!ok && text.contains("holds no previous web bundle"), "{text}");
    assert_eq!(read(&tmp.path().join("other/keep.txt")), "keep");
}

#[test]
fn index_html_sets_base_href_absolute_urls_and_sal_root() {
    let tmp = TempDir::new("web_base_default");
    tmp.write("app.sal", APP_SAL);
    let (ok, text) = web(tmp.path(), &["app.sal", "-o", "dist"]);
    assert!(ok, "{text}");
    let html = read(&tmp.path().join("dist/index.html"));
    for needle in [
        "<base href=\"/\">",
        "<div id=\"app\" class=\"sal-root\"></div>",
        "wasmUrl: new URL(\"./app.wasm\", document.baseURI).href",
        "bridgeUrl: new URL(\"./app.wasm.mjs\", document.baseURI).href",
        "manifestUrl: new URL(\"./web-manifest.json\", document.baseURI).href",
    ] {
        assert!(html.contains(needle), "index.html lacks `{needle}`:\n{html}");
    }
    let base_at = html.find("<base ").expect("base");
    assert!(html.find("<link").is_some_and(|l| base_at < l), "<base> must precede every relative URL:\n{html}");
    let app_mjs = read(&tmp.path().join("dist/sal-web/app.mjs"));
    assert!(app_mjs.contains("manifestUrl") && app_mjs.contains("loadInfo"), "embedded shell must accept manifestUrl gracefully");

    let tmp = manifest_workspace("web_base_custom", r#"{"base": "/my-app/"}"#);
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    let dist = tmp.path().join("dist");
    assert!(read(&dist.join("index.html")).contains("<base href=\"/my-app/\">"));
    assert_eq!(read(&dist.join("_redirects")), "/my-app/* /my-app/index.html 200\n");
    assert_eq!(read_json(&dist.join("web-manifest.json"))["base"], "/my-app/");
    for (tag, bad) in [("rel", "app/"), ("proto", "//evil.example/"), ("quote", "/a\\\"b/"), ("lt", "/a<b/"), ("space", "/a b/"), ("noslash", "/app")] {
        assert_rejected(&format!("web_base_{tag}"), &format!("{{\"base\": \"{bad}\"}}"), "`web.base` must be");
    }
}

#[test]
fn stdlib_web_build_defaults_entries_to_app_hooks() {
    let flag = stdlib_flag();
    let tmp = TempDir::new("web_hooks");
    tmp.write("app.sal", HOOKS_SAL);
    let (ok, text) = web(tmp.path(), &[&flag, "app.sal", "-o", "dist"]);
    assert!(ok, "salAppInit / salAppEvent must tree-shake native-only stdlib modules away: {text}");
    let manifest = read_json(&tmp.path().join("dist/web-manifest.json"));
    let mut entries: Vec<String> = manifest["app"]["entries"].as_array().expect("entries").iter().filter_map(|v| v.as_str().map(str::to_owned)).collect();
    entries.sort();
    assert_eq!(entries, ["salAppEvent", "salAppInit"]);
    let plain = TempDir::new("web_no_hooks");
    plain.write("app.sal", APP_SAL);
    let (ok, text) = web(plain.path(), &[&flag, "app.sal", "-o", "dist"]);
    assert!(!ok && text.contains("not WebAssembly-compatible"), "without hooks or --entry the whole stdlib is compiled: {text}");
}

#[test]
fn lazy_chunks_compile_in_the_app_context_with_stdlib_and_dependencies() {
    let tmp = TempDir::new("web_chunk_ctx");
    tmp.write("src/main.sal", APP_SAL);
    tmp.write("src/core.sal", CORE_SAL);
    tmp.write("deps/math/lib.sal", MATH_DEP);
    tmp.write("islands/game.sal", GAME_SAL);
    tmp.write("islands/hashy.sal", HASH_SAL);
    tmp.write(
        "sal.manifest.json",
        r#"{"name": "ctx", "sources": ["src"], "entries": ["greet"], "dependencies": {"math": {"path": "deps/math/lib.sal"}},
            "web": {"chunks": {"game": {"source": "islands/game.sal", "entries": ["step"]}, "hashy": {"source": "islands/hashy.sal"}}}}"#,
    );
    let (ok, text) = web(tmp.path(), &[&stdlib_flag(), "--manifest", "sal.manifest.json", "-o", "dist"]);
    assert!(ok, "chunks using `use math` / `use app::core` / `use stdlib::hash` must compile: {text}");
    let dist = tmp.path().join("dist");
    let app = assert_wasm(&dist.join("app.wasm"));
    let game = assert_wasm(&dist.join("chunks/game.wasm"));
    assert_eq!(global_count(&game), 2, "a zero-alloc chunk stays heap-free under --stdlib + deps");
    assert!(game.len() < app.len(), "game chunk ({} B) must stay smaller than the app ({} B)", game.len(), app.len());
    let loader = read(&dist.join("chunks/game.wasm.mjs"));
    assert!(loader.contains("step") && !loader.contains("dropMe") && !loader.contains("greet"), "chunk must be tree-shaken to `step`");
    assert_wasm(&dist.join("chunks/hashy.wasm"));
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["chunks"]["hashy"]["entries"], serde_json::json!(["prime"]), "default chunk roots are its own functions");
}

#[test]
fn runtime_dir_is_contained_and_labels_never_leak_host_paths() {
    let tmp = manifest_workspace("web_rt_label", r#"{"runtime_dir": "./rt/"}"#);
    tmp.write("rt/APP.MJS", RUNTIME_APP);
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    let text = read(&tmp.path().join("dist/web-manifest.json"));
    let manifest: serde_json::Value = serde_json::from_str(&text).expect("json");
    assert_eq!(manifest["runtime"]["source"], "rt");
    let host = tmp.path().canonicalize().expect("canon");
    assert!(!text.contains(host.to_str().expect("utf8")) && !text.contains(tmp.path().to_str().expect("utf8")), "host path leaked:\n{text}");
    assert_eq!(read(&tmp.path().join("dist/sal-web/app.mjs")), RUNTIME_APP, "APP.MJS must replace the embedded shell");
    assert_eq!(manifest["runtime"]["files"], serde_json::json!(["apollo.css", "app.mjs"]));

    assert_rejected("web_chunk_case", r#"{"chunks": {"Game": {"source": "islands/mini_game.sal"}, "game": {"source": "islands/mini_game.sal"}}}"#, "differ in more than letter case");
    assert_rejected("web_rt_dotdot", r#"{"runtime_dir": "../rt"}"#, "path traversal");
    assert_rejected("web_rt_abs", r#"{"runtime_dir": "/usr/share"}"#, "absolute paths are not allowed");
    assert_rejected("web_rt_plain_dir", r#"{"runtime_dir": "data"}"#, "must be a directory containing");
    let dup = manifest_workspace("web_rt_dup", r#"{"runtime_dir": "rt"}"#);
    dup.write("rt/app.mjs", RUNTIME_APP);
    dup.write("rt/App.mjs", RUNTIME_APP);
    let out = build_manifest(&dup);
    assert!(!out.status.success() && output_text(&out).contains("differ in more than letter case"), "{}", output_text(&out));
    #[cfg(unix)]
    {
        let link = manifest_workspace("web_rt_link", r#"{"runtime_dir": "rt"}"#);
        link.write("outside/app.mjs", RUNTIME_APP);
        std::os::unix::fs::symlink(link.path().join("outside"), link.path().join("rt")).expect("symlink");
        let out = build_manifest(&link);
        assert!(!out.status.success() && output_text(&out).contains("symbolic links"), "{}", output_text(&out));
    }
}

#[test]
fn runtime_discovery_never_walks_above_the_workspace_root() {
    let tmp = TempDir::new("web_rt_parent");
    tmp.write("packages/sal-web/app.mjs", "throw new Error('parent runtime');\n");
    tmp.write("ws/src/main.sal", APP_SAL);
    tmp.write("ws/sal.manifest.json", r#"{"name": "ws", "sources": ["src"], "entries": ["greet"]}"#);
    let ws = tmp.path().join("ws");
    let (ok, text) = web(&ws, &["--manifest", "sal.manifest.json", "-o", "dist"]);
    assert!(ok, "{text}");
    assert_eq!(read_json(&ws.join("dist/web-manifest.json"))["runtime"]["source"], "embedded", "a parent packages/sal-web must be ignored");
    tmp.write("ws/packages/sal-web/app.mjs", RUNTIME_APP);
    let (ok, text) = web(&ws, &["--manifest", "sal.manifest.json", "-o", "dist"]);
    assert!(ok, "{text}");
    assert_eq!(read_json(&ws.join("dist/web-manifest.json"))["runtime"]["source"], "packages/sal-web");
    assert_eq!(read(&ws.join("dist/sal-web/app.mjs")), RUNTIME_APP);
}

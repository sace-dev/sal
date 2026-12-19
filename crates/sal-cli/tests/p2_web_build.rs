//! `sal build --target web`: one-command static web bundles (single file and manifest-driven
//! with lazy chunks + assets), HTML-escaped titles, and fail-closed target / path validation.

#[path = "p2_web_build/audit2.rs"]
mod audit2;

#[path = "p2_web_build/polish.rs"]
mod polish;

#[path = "p2_web_build/gpu.rs"]
mod gpu;

mod common;

use common::{TempDir, output_text, require_node_on_path, sal};
use std::fs;
use std::path::Path;

const APP_SAL: &str = "function greet() returns String\n effects none\ndo\n return \"hello web\"\nend\n";

const CHUNK_SAL: &str = "function score(x: Int) returns Int\n effects none\ndo\n return x * 2 + 1\nend\n\
function dropMe(x: Int) returns Int\n effects none\ndo\n return x - 1\nend\n";

const IO_SAL: &str = "function readPort(x: Int) returns Int\n effects [io]\ndo\n return x\nend\n";

fn uleb(bytes: &[u8], pos: &mut usize) -> u32 {
    let (mut val, mut shift) = (0u32, 0u32);
    loop {
        let b = bytes[*pos];
        *pos += 1;
        val |= u32::from(b & 0x7F) << shift;
        if b & 0x80 == 0 {
            return val;
        }
        shift += 7;
    }
}

/// Payload of WebAssembly section `id`, if present.
fn section(bytes: &[u8], id: u8) -> Option<&[u8]> {
    let mut pos = 8;
    while pos < bytes.len() {
        let sid = bytes[pos];
        pos += 1;
        let len = uleb(bytes, &mut pos) as usize;
        if sid == id {
            return Some(&bytes[pos..pos + len]);
        }
        pos += len;
    }
    None
}

/// Number of globals (`$sp` + `$top` only for a zero-alloc module).
fn global_count(bytes: &[u8]) -> u32 {
    section(bytes, 6).map_or(0, |p| uleb(p, &mut 0))
}

fn assert_wasm(path: &Path) -> Vec<u8> {
    let bytes = fs::read(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()));
    assert_eq!(&bytes[..8], b"\0asm\x01\0\0\0", "{} is not a WebAssembly 1.0 module", path.display());
    bytes
}

fn read_json(path: &Path) -> serde_json::Value {
    serde_json::from_str(&fs::read_to_string(path).expect("read json")).expect("valid json")
}

#[test]
fn single_file_web_build_emits_static_bundle() {
    let tmp = TempDir::new("web_single");
    tmp.write("app.sal", APP_SAL);
    let out = sal(tmp.path(), &["build", "--target", "web", "app.sal", "-o", "dist"]);
    let text = output_text(&out);
    assert!(out.status.success(), "web build failed: {text}");
    assert!(text.contains("Built web bundle in dist: app.wasm ("), "summary: {text}");
    assert!(text.contains("+ 0 lazy chunk(s)"), "summary: {text}");
    let dist = tmp.path().join("dist");
    for f in ["index.html", "_redirects", "app.wasm", "app.wasm.mjs", "web-manifest.json", "sal-web/app.mjs", "sal-web/apollo.css"] {
        assert!(dist.join(f).is_file(), "missing dist/{f}");
    }
    let wasm = assert_wasm(&dist.join("app.wasm"));
    assert!(fs::read_to_string(dist.join("app.wasm.mjs")).expect("loader").contains("export async function instantiateSal"));
    assert_eq!(fs::read_to_string(dist.join("_redirects")).expect("redirects"), "/* /index.html 200\n");
    let html = fs::read_to_string(dist.join("index.html")).expect("index.html");
    for needle in ["<title>app</title>", "<div id=\"app\" class=\"sal-root\"></div>", "<base href=\"/\">", "import { mountSalApp } from \"./sal-web/app.mjs\"", "./sal-web/apollo.css", "\"./app.wasm\"", "\"./app.wasm.mjs\""] {
        assert!(html.contains(needle), "index.html lacks `{needle}`:\n{html}");
    }
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["app"]["wasm"], "app.wasm");
    assert_eq!(manifest["app"]["wasm_bytes"].as_u64(), Some(wasm.len() as u64));
    assert_eq!(manifest["runtime"]["source"], "embedded");
    assert!(manifest["chunks"].as_object().is_some_and(serde_json::Map::is_empty));
    if require_node_on_path() {
        let check = std::process::Command::new("node").arg("--check").arg(dist.join("sal-web/app.mjs")).output().expect("run node");
        assert!(check.status.success(), "embedded app.mjs is not valid ES: {}", output_text(&check));
    }
}

/// Writes a manifest workspace with `src/main.sal`, `islands/mini_game.sal` and `data/info.json`.
fn manifest_workspace(tag: &str, web: &str) -> TempDir {
    let tmp = TempDir::new(tag);
    tmp.write("src/main.sal", APP_SAL);
    tmp.write("islands/mini_game.sal", CHUNK_SAL);
    tmp.write("data/info.json", "{\"level\": 3}\n");
    tmp.write("sal.manifest.json", &format!("{{\"name\": \"webapp\", \"sources\": [\"src\"], \"entries\": [\"greet\"], \"web\": {web}}}"));
    tmp
}

fn build_manifest(tmp: &TempDir) -> std::process::Output {
    sal(tmp.path(), &["build", "--target", "web", "--manifest", "sal.manifest.json", "-o", "dist"])
}

#[test]
fn manifest_web_build_with_lazy_chunk_assets_and_escaped_title() {
    let web = r#"{"title": "</title><script>alert(1)</script> & 'Q' \"x\"",
        "chunks": {"mini_game": {"source": "islands/mini_game.sal", "entries": ["score"], "memory_pages": 2}},
        "assets": ["data/info.json"], "runtime_dir": "rt"}"#;
    let tmp = manifest_workspace("web_manifest", web);
    tmp.write("rt/app.mjs", "export async function mountSalApp() {}\n");
    tmp.write("rt/app_loop.mjs", "export const loop = 1;\n");
    tmp.write("rt/tests/app_cases.mjs", "throw new Error('test-only');\n");
    tmp.write("rt/README.md", "# runtime\n");
    let out = build_manifest(&tmp);
    let text = output_text(&out);
    assert!(out.status.success(), "manifest web build failed: {text}");
    assert!(text.contains("+ 1 lazy chunk(s)"), "summary: {text}");
    let dist = tmp.path().join("dist");
    for f in ["app.wasm", "chunks/mini_game.wasm", "chunks/mini_game.wasm.mjs", "data/info.json", "index.html", "_redirects"] {
        assert!(dist.join(f).is_file(), "missing dist/{f}");
    }
    let app = assert_wasm(&dist.join("app.wasm"));
    let chunk = assert_wasm(&dist.join("chunks/mini_game.wasm"));
    assert_eq!(global_count(&chunk), 2, "lazy chunk must stay zero-alloc ($sp + $top only)");
    assert!(global_count(&app) > 2, "String-returning app must carry the lazy WASM heap");
    assert!(chunk.len() < app.len(), "zero-alloc chunk ({} B) must be smaller than the heap app ({} B)", chunk.len(), app.len());
    let memory = section(&chunk, 5).expect("memory section");
    assert_eq!(uleb(memory, &mut 2), 2, "chunk memory_pages");
    let chunk_js = fs::read_to_string(dist.join("chunks/mini_game.wasm.mjs")).expect("chunk loader");
    assert!(chunk_js.contains("score") && !chunk_js.contains("dropMe"), "chunk must be tree-shaken to its entries");
    assert_eq!(fs::read_to_string(dist.join("data/info.json")).expect("asset"), "{\"level\": 3}\n");
    let html = fs::read_to_string(dist.join("index.html")).expect("index.html");
    assert!(!html.contains("<script>alert") && !html.contains("</title><script"), "title injection:\n{html}");
    assert!(html.contains("<title>&lt;/title&gt;&lt;script&gt;alert(1)&lt;/script&gt; &amp; &#39;Q&#39; &quot;x&quot;</title>"), "escaped title:\n{html}");
    assert_eq!(html.matches("<script").count(), 1, "exactly one (module) script:\n{html}");
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["chunks"]["mini_game"]["wasm"], "chunks/mini_game.wasm");
    assert_eq!(manifest["chunks"]["mini_game"]["wasm_bytes"].as_u64(), Some(chunk.len() as u64));
    assert_eq!(manifest["app"]["entries"][0], "greet");
    assert_eq!(manifest["assets"][0], "data/info.json");
    let sal_web = dist.join("sal-web");
    assert_eq!(fs::read_to_string(sal_web.join("app.mjs")).expect("runtime app.mjs"), "export async function mountSalApp() {}\n");
    assert!(sal_web.join("app_loop.mjs").is_file() && sal_web.join("apollo.css").is_file(), "runtime helpers + embedded css");
    assert!(!sal_web.join("tests").exists() && !sal_web.join("README.md").exists(), "only top-level .mjs / .css runtime files");
    assert_eq!(manifest["runtime"]["files"], serde_json::json!(["apollo.css", "app.mjs", "app_loop.mjs"]));
}

fn assert_rejected(tag: &str, web: &str, needle: &str) {
    let tmp = manifest_workspace(tag, web);
    let out = build_manifest(&tmp);
    let text = output_text(&out);
    assert!(!out.status.success(), "{tag}: must fail closed, got: {text}");
    assert!(text.contains(needle), "{tag}: expected `{needle}` in: {text}");
    assert!(!tmp.path().join("dist/index.html").exists(), "{tag}: no bundle may be written");
}

#[test]
fn web_build_fails_closed_on_native_effects_and_path_escapes() {
    let tmp = TempDir::new("web_io");
    tmp.write("io.sal", IO_SAL);
    let out = sal(tmp.path(), &["build", "--target", "web", "io.sal", "-o", "dist"]);
    let text = output_text(&out);
    assert!(!out.status.success(), "effects [io] must be rejected: {text}");
    assert!(text.contains("UsesEffect(io)") && text.contains("readPort"), "io diagnostic: {text}");
    assert!(!tmp.path().join("dist").exists(), "nothing written for a rejected app");

    assert_rejected("web_asset_dotdot", r#"{"assets": ["../secret.json"]}"#, "path traversal");
    assert_rejected("web_asset_abs", r#"{"assets": ["/etc/hosts"]}"#, "absolute paths are not allowed");
    assert_rejected("web_asset_reserved", r#"{"assets": ["Index.html"]}"#, "would overwrite the generated `index.html`");
    assert_rejected("web_chunk_dotdot", r#"{"chunks": {"evil": {"source": "../outside.sal"}}}"#, "path traversal");
    assert_rejected("web_chunk_name", r#"{"chunks": {"../x": {"source": "islands/mini_game.sal"}}}"#, "invalid web chunk name");
    assert_rejected("web_unknown", r#"{"bogus": 1}"#, "unknown `web` field `bogus`");
    let io_chunk = manifest_workspace("web_chunk_io", r#"{"chunks": {"io": {"source": "islands/io.sal"}}}"#);
    io_chunk.write("islands/io.sal", IO_SAL);
    let out = build_manifest(&io_chunk);
    assert!(!out.status.success() && output_text(&out).contains("web chunk `io` is not WebAssembly-compatible"), "{}", output_text(&out));
}

#[cfg(unix)]
#[test]
fn web_build_rejects_reserved_and_symlinked_assets() {
    let tmp = manifest_workspace("web_reserved", r#"{"assets": ["chunks"]}"#);
    tmp.write("chunks/x.txt", "x");
    let out = build_manifest(&tmp);
    assert!(!out.status.success() && output_text(&out).contains("would overwrite the generated `chunks`"), "{}", output_text(&out));

    let tmp = manifest_workspace("web_symlink", r#"{"assets": ["public"]}"#);
    tmp.write("public/ok.txt", "ok");
    std::os::unix::fs::symlink("/etc/hosts", tmp.path().join("public/leak.txt")).expect("symlink");
    let out = build_manifest(&tmp);
    let text = output_text(&out);
    assert!(!out.status.success() && text.contains("symbolic links"), "{text}");
    assert!(!tmp.path().join("dist/public/leak.txt").exists());
}

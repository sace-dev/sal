//! Stage 3 page polish for `sal build --target web`: `web.stylesheets`, `web.favicon` and
//! `web.description` in `index.html`, the `404.html` SPA fallback beside `_redirects`, dedup
//! against `web.assets`, and fail-closed validation of the new manifest fields.

use super::common::{output_text, sal};
use super::{assert_rejected, build_manifest, manifest_workspace, read_json};
use std::fs;

fn read(path: &std::path::Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

#[test]
fn stylesheets_favicon_description_and_404_fallback() {
    let web = r#"{"description": "</title><script>alert(1)</script> & \"q\"",
        "stylesheets": ["assets/site.css", "./theme/extra.CSS"], "favicon": "assets/favicon.svg", "assets": ["assets"]}"#;
    let tmp = manifest_workspace("web_polish", web);
    tmp.write("assets/site.css", "body { color: red; }\n");
    tmp.write("assets/favicon.svg", "<svg xmlns=\"http://www.w3.org/2000/svg\"/>\n");
    tmp.write("theme/extra.CSS", "h1 { margin: 0; }\n");
    let out = build_manifest(&tmp);
    let text = output_text(&out);
    assert!(out.status.success(), "polished web build failed: {text}");
    assert!(text.contains("assets: 3 file(s)"), "stylesheets / favicon deduplicated against web.assets: {text}");
    let dist = tmp.path().join("dist");
    assert_eq!(read(&dist.join("assets/site.css")), "body { color: red; }\n");
    assert_eq!(read(&dist.join("theme/extra.CSS")), "h1 { margin: 0; }\n");
    assert!(dist.join("assets/favicon.svg").is_file());
    let html = read(&dist.join("index.html"));
    assert!(
        html.contains("<link rel=\"stylesheet\" href=\"./sal-web/apollo.css\">\n<link rel=\"stylesheet\" href=\"./assets/site.css\">\n<link rel=\"stylesheet\" href=\"./theme/extra.CSS\">\n"),
        "stylesheets right after apollo.css:\n{html}"
    );
    assert!(html.contains("<link rel=\"icon\" type=\"image/svg+xml\" href=\"./assets/favicon.svg\">"), "favicon:\n{html}");
    assert!(
        html.contains("<meta name=\"description\" content=\"&lt;/title&gt;&lt;script&gt;alert(1)&lt;/script&gt; &amp; &quot;q&quot;\">"),
        "escaped description:\n{html}"
    );
    assert!(!html.contains("<script>alert"), "description injection:\n{html}");
    assert_eq!(html.matches("<script").count(), 1, "exactly one (module) script:\n{html}");
    assert_eq!(read(&dist.join("404.html")), html, "404.html must equal index.html");
    assert!(dist.join("_redirects").is_file());
    let manifest_text = read(&dist.join("web-manifest.json"));
    let root = tmp.path().to_string_lossy().into_owned();
    assert!(!manifest_text.contains(&root), "host path leaked into web-manifest.json:\n{manifest_text}");
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["stylesheets"], serde_json::json!(["assets/site.css", "theme/extra.CSS"]));
    assert_eq!(manifest["favicon"], "assets/favicon.svg");
    assert_eq!(manifest["fallback"], serde_json::json!(["_redirects", "404.html"]));
    assert_eq!(manifest["assets"], serde_json::json!(["assets/favicon.svg", "assets/site.css", "theme/extra.CSS"]));
}

#[test]
fn favicon_mime_types_and_backwards_compatible_defaults() {
    for (file, mime) in [("icon.PNG", "image/png"), ("icon.ico", "image/x-icon"), ("icon.webp", "image/webp")] {
        let tmp = manifest_workspace("web_favicon", &format!(r#"{{"favicon": "img/{file}"}}"#));
        tmp.write(&format!("img/{file}"), "icon");
        let out = build_manifest(&tmp);
        assert!(out.status.success(), "{file}: {}", output_text(&out));
        let html = read(&tmp.path().join("dist/index.html"));
        assert!(html.contains(&format!("<link rel=\"icon\" type=\"{mime}\" href=\"./img/{file}\">")), "{file}:\n{html}");
        assert_eq!(read(&tmp.path().join(format!("dist/img/{file}"))), "icon");
    }
    let tmp = manifest_workspace("web_polish_defaults", "{}");
    let out = build_manifest(&tmp);
    assert!(out.status.success(), "{}", output_text(&out));
    let dist = tmp.path().join("dist");
    let html = read(&dist.join("index.html"));
    assert!(!html.contains("rel=\"icon\"") && !html.contains("name=\"description\""), "no optional tags:\n{html}");
    assert_eq!(html.matches("rel=\"stylesheet\"").count(), 1, "only apollo.css:\n{html}");
    assert_eq!(read(&dist.join("404.html")), html);
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["stylesheets"], serde_json::json!([]));
    assert!(manifest["favicon"].is_null());
    assert_eq!(manifest["fallback"], serde_json::json!(["_redirects", "404.html"]));
}

#[test]
fn page_polish_fields_fail_closed() {
    let long = "d".repeat(321);
    let cases: [(&str, String, &str); 13] = [
        ("web_css_traversal", r#"{"stylesheets": ["../outside.css"]}"#.into(), "path traversal"),
        ("web_css_absolute", r#"{"stylesheets": ["/etc/site.css"]}"#.into(), "absolute paths are not allowed"),
        ("web_css_ext", r#"{"stylesheets": ["data/info.json"]}"#.into(), "must have one of the extensions .css"),
        ("web_css_quote", r#"{"stylesheets": ["a\"b.css"]}"#.into(), "may not contain whitespace, quotes"),
        ("web_css_angle", r#"{"stylesheets": ["a<b>.css"]}"#.into(), "may not contain whitespace, quotes"),
        ("web_css_dup", r#"{"stylesheets": ["s.css", "./S.css"]}"#.into(), "duplicate stylesheet"),
        ("web_css_missing", r#"{"stylesheets": ["missing.css"]}"#.into(), "web.stylesheets `missing.css`"),
        ("web_icon_ext", r#"{"favicon": "data/info.json"}"#.into(), "must have one of the extensions .svg, .png, .ico, .webp"),
        ("web_icon_traversal", r#"{"favicon": "../x.svg"}"#.into(), "path traversal"),
        ("web_desc_ctrl", r#"{"description": "bad\u0007"}"#.into(), "`web.description` must be"),
        ("web_desc_long", format!(r#"{{"description": "{long}"}}"#), "`web.description` must be"),
        ("web_404_asset", r#"{"assets": ["404.html"]}"#.into(), "would overwrite the generated `404.html`"),
        ("web_404_asset_case", r#"{"assets": ["404.HTML"]}"#.into(), "would overwrite the generated `404.html`"),
    ];
    for (tag, web, needle) in &cases {
        assert_rejected(tag, web, needle);
    }
}

#[cfg(unix)]
#[test]
fn symlinked_stylesheet_and_favicon_dirs_are_rejected() {
    let tmp = manifest_workspace("web_css_symlink", r#"{"stylesheets": ["assets/leak.css"]}"#);
    tmp.write("assets/ok.css", "x");
    std::os::unix::fs::symlink("/etc/hosts", tmp.path().join("assets/leak.css")).expect("symlink");
    let out = build_manifest(&tmp);
    let text = output_text(&out);
    assert!(!out.status.success() && text.contains("symbolic links are not allowed"), "{text}");
    assert!(!tmp.path().join("dist/index.html").exists());

    let tmp = manifest_workspace("web_icon_dir", r#"{"favicon": "icons.svg"}"#);
    tmp.write("icons.svg/inner.txt", "x");
    let out = sal(tmp.path(), &["build", "--target", "web", "--manifest", "sal.manifest.json", "-o", "dist"]);
    let text = output_text(&out);
    assert!(!out.status.success() && text.contains("must be a regular file"), "{text}");
}

//! `web.shaders` + `web.fullscreen`: a full-screen `sal-gpu` app (app + `sim` chunk + fragment
//! and points shaders written in SAL) builds into one static bundle with the real
//! `packages/sal-web` runtime, and bad shader names / paths / stages fail closed.

use super::common::{TempDir, output_text, sal};
use super::{assert_rejected, assert_wasm, read_json};
use std::fs;
use std::path::Path;

const PIXEL: &str = "record GpuPixel\n  r: Float32\n  g: Float32\n  b: Float32\n  a: Float32\nend\n";

const FX_SAL: &str = "\
function shade(u: Float32, v: Float32, time: Float32, aspect: Float32, mx: Float32, my: Float32, down: Float32, preset: Float32, flags: Float32, params: Array<Float32, 64>) returns GpuPixel\n  effects none\ndo\n\
  let g: Float32 = 0.5 + 0.5 * f32Sin(time + u * 6.0 + arrayGet(params, 0))\n\
  return GpuPixel(r: u, g: g, b: v, a: 1.0)\nend\n";

const STARS_SAL: &str = "\
record GpuPointOut\n  cx: Float32\n  cy: Float32\n  cz: Float32\n  cw: Float32\n  size: Float32\n  r: Float32\n  g: Float32\n  b: Float32\n  a: Float32\n  sharp: Float32\nend\n\
function shadePoint(x: Float32, y: Float32, z: Float32, w: Float32, time: Float32, aspect: Float32, dpr: Float32, preset: Float32, flags: Float32) returns GpuPointOut\n  effects none\ndo\n\
  return GpuPointOut(cx: x / aspect, cy: y, cz: z, cw: 1.0, size: (2.0 + w) * dpr, r: 0.7, g: 0.8, b: 1.0, a: 1.0, sharp: 2.0)\nend\n\
function shadeDot(dx: Float32, dy: Float32, r: Float32, g: Float32, b: Float32, a: Float32, sharp: Float32) returns GpuPixel\n  effects none\ndo\n\
  let f: Float32 = f32Max(0.0, 1.0 - f32Sqrt(dx * dx + dy * dy)) * a\n\
  return GpuPixel(r: r * f, g: g * f, b: b * f, a: f)\nend\n";

const SIM_SAL: &str = "function step(x: Int) returns Int\n effects none\ndo\n return x * 3 + 1\nend\n";
const APP_SAL: &str = "function greet() returns String\n effects none\ndo\n return \"gpu app\"\nend\n";

fn read(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|e| panic!("read {}: {e}", path.display()))
}

/// Copies the real top-level `packages/sal-web` runtime files into `tmp/packages/sal-web`.
fn copy_real_runtime(tmp: &TempDir) {
    let src = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../packages/sal-web");
    for entry in fs::read_dir(&src).unwrap_or_else(|e| panic!("read {}: {e}", src.display())) {
        let path = entry.expect("runtime entry").path();
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or_default().to_owned();
        if path.is_file() && path.extension().is_some_and(|e| e == "mjs" || e == "css") {
            tmp.write(&format!("packages/sal-web/{name}"), &read(&path));
        }
    }
}

#[test]
fn fullscreen_gpu_app_with_chunk_and_sal_shaders() {
    let tmp = TempDir::new("web_gpu_full");
    tmp.write("src/app.sal", APP_SAL);
    tmp.write("islands/sim.sal", SIM_SAL);
    tmp.write("shaders/fx.sal", &format!("{PIXEL}{FX_SAL}"));
    tmp.write("shaders/stars.sal", &format!("{PIXEL}{STARS_SAL}"));
    tmp.write(
        "sal.manifest.json",
        r#"{"name": "gpuapp", "sources": ["src"], "entries": ["greet"], "web": {"fullscreen": true,
            "chunks": {"sim": {"source": "islands/sim.sal"}},
            "shaders": {"fx": {"entry": "shaders/fx.sal", "stage": "fragment"}, "star-field_2": {"entry": "./shaders/stars.sal", "stage": "points"}}}}"#,
    );
    copy_real_runtime(&tmp);
    let out = sal(tmp.path(), &["build", "--target", "web", "--manifest", "sal.manifest.json", "-o", "dist"]);
    let text = output_text(&out);
    assert!(out.status.success(), "gpu web build failed: {text}");
    assert!(text.contains("+ 1 lazy chunk(s) + 2 shader(s)"), "summary: {text}");
    let dist = tmp.path().join("dist");
    assert_wasm(&dist.join("app.wasm"));
    assert_wasm(&dist.join("chunks/sim.wasm"));
    let html = read(&dist.join("index.html"));
    assert!(html.contains("<meta name=\"viewport\" content=\"width=device-width, initial-scale=1, maximum-scale=1, user-scalable=no, viewport-fit=cover\">"), "{html}");
    assert!(html.contains("<body class=\"sal-gpu-fullscreen\">\n<div id=\"app\" class=\"sal-root\">"), "{html}");
    assert_eq!(read(&dist.join("404.html")), html);
    let fx_wgsl = read(&dist.join("shaders/fx.wgsl"));
    for needle in ["@group(0) @binding(0) var<uniform> sal_uni: SalUniforms;", "fn vs_main(", "fn fs_main(", "shade("] {
        assert!(fx_wgsl.contains(needle), "fx.wgsl missing `{needle}`:\n{fx_wgsl}");
    }
    let fx_glsl = read(&dist.join("shaders/fx.glsl"));
    for needle in ["#version 300 es", "uniform vec4 u_meta;", "uniform vec4 u_ctrl;", "uniform vec4 u_params[16];", "in vec2 v_uv;", "void main()"] {
        assert!(fx_glsl.contains(needle), "fx.glsl missing `{needle}`:\n{fx_glsl}");
    }
    assert!(!fx_glsl.contains("#pragma sal-fragment"), "{fx_glsl}");
    let star_glsl = read(&dist.join("shaders/star-field_2.glsl"));
    assert!(star_glsl.contains("in vec4 a_vert;") && star_glsl.contains("\n#pragma sal-fragment\n#version 300 es\n"), "{star_glsl}");
    assert!(read(&dist.join("shaders/star-field_2.wgsl")).contains("shadeDot("));
    let manifest = read_json(&dist.join("web-manifest.json"));
    assert_eq!(manifest["shaders"]["fx"], serde_json::json!({"wgsl": "./shaders/fx.wgsl", "glsl": "./shaders/fx.glsl", "stage": "fragment"}));
    assert_eq!(manifest["shaders"]["star-field_2"]["stage"], "points");
    assert_eq!(manifest["chunks"]["sim"]["wasm"], "chunks/sim.wasm");
    assert_eq!(manifest["runtime"]["source"], "packages/sal-web");
    for f in ["sal-web/gpu.mjs", "sal-web/gpu_wgsl.mjs", "sal-web/gpu_webgl.mjs", "sal-web/apollo_gpu.css"] {
        assert!(dist.join(f).is_file(), "missing dist/{f}");
    }
    assert!(read(&dist.join("sal-web/apollo_gpu.css")).contains("body.sal-gpu-fullscreen"));
}

#[test]
fn bad_shader_names_paths_and_stages_fail_closed() {
    let shader = |name: &str, body: &str| format!(r#"{{"shaders": {{"{name}": {body}}}}}"#);
    let cases = [
        ("gpu_traverse", shader("fx", r#"{"entry": "../escape.sal"}"#), "web.shaders.fx.entry"),
        ("gpu_abs", shader("fx", r#"{"entry": "/etc/fx.sal"}"#), "web.shaders.fx.entry"),
        ("gpu_upper", shader("Fx", r#"{"entry": "fx.sal"}"#), "invalid web shader name `Fx`"),
        ("gpu_dots", shader("../fx", r#"{"entry": "fx.sal"}"#), "invalid web shader name `../fx`"),
        ("gpu_empty", shader("", r#"{"entry": "fx.sal"}"#), "invalid web shader name ``"),
        ("gpu_ext", shader("fx", r#"{"entry": "fx.wgsl"}"#), "must be a .sal file"),
        ("gpu_stage", shader("fx", r#"{"entry": "fx.sal", "stage": "vertex"}"#), "web.shaders.fx.stage must be one of"),
        ("gpu_key", shader("fx", r#"{"entry": "fx.sal", "src": "x"}"#), "web.shaders.fx has unknown field `src`"),
        ("gpu_full", r#"{"fullscreen": "yes"}"#.to_owned(), "`web.fullscreen` must be `true` or `false`"),
    ];
    for (tag, web, needle) in cases {
        assert_rejected(tag, &web, needle);
    }
}

#[test]
fn shader_with_bad_entry_contract_fails_closed() {
    let tmp = TempDir::new("web_gpu_contract");
    tmp.write("src/app.sal", APP_SAL);
    tmp.write("fx.sal", &format!("{PIXEL}function shade(u: Float32) returns GpuPixel\n  effects none\ndo\n  return GpuPixel(r: u, g: u, b: u, a: 1.0)\nend\n"));
    tmp.write("sal.manifest.json", r#"{"name": "gpuapp", "sources": ["src"], "entries": ["greet"], "web": {"shaders": {"fx": {"entry": "fx.sal"}}}}"#);
    let out = sal(tmp.path(), &["build", "--target", "web", "--manifest", "sal.manifest.json", "-o", "dist"]);
    let text = output_text(&out);
    assert!(!out.status.success(), "bad shade arity must fail: {text}");
    assert!(text.contains("web shader `fx`"), "{text}");
    assert!(!tmp.path().join("dist").exists(), "no bundle may be written: {text}");
}

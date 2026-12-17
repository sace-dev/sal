//! `sal emit glsl|wgsl [--stage=library|fragment|points]`: pure-SAL GPU shaders from the CLI.

use super::common::{TempDir, output_text, sal};

const FX: &str = "record GpuPixel\n  r: Float32\n  g: Float32\n  b: Float32\n  a: Float32\nend\n\
function shade(u: Float32, v: Float32, time: Float32, aspect: Float32, mx: Float32, my: Float32, down: Float32, preset: Float32, flags: Float32) returns GpuPixel\n  effects none\ndo\n\
  return GpuPixel(r: u, g: f32Sin(time), b: v, a: 1.0)\nend\n";

fn emit(tmp: &TempDir, args: &[&str]) -> (bool, String, String) {
    let out = sal(tmp.path(), args);
    (out.status.success(), String::from_utf8_lossy(&out.stdout).into_owned(), output_text(&out))
}

#[test]
fn emit_glsl_and_wgsl_stages() {
    let tmp = TempDir::new("emit_gpu_stage");
    tmp.write("fx.sal", FX);
    let (ok, glsl, text) = emit(&tmp, &["emit", "glsl", "--stage=fragment", "fx.sal"]);
    assert!(ok, "{text}");
    assert!(glsl.starts_with("#version 300 es\n") && glsl.contains("uniform vec4 u_params[16];") && glsl.contains("in vec2 v_uv;"), "{glsl}");
    let (ok, lib, text) = emit(&tmp, &["emit", "glsl", "fx.sal"]);
    assert!(ok && lib.contains("GpuPixel shade(") && !lib.contains("void main()"), "{text}");
    let (ok, wgsl, text) = emit(&tmp, &["emit", "wgsl", "--stage", "fragment", "fx.sal"]);
    assert!(ok && wgsl.contains("@group(0) @binding(0) var<uniform> sal_uni: SalUniforms;") && wgsl.contains("fn fs_main("), "{text}");
    let (ok, plain, text) = emit(&tmp, &["emit", "wgsl", "fx.sal"]);
    assert!(ok && !plain.contains("fn fs_main("), "plain WGSL emit unchanged: {text}");
    let (ok, _, text) = emit(&tmp, &["emit", "wgsl", "--stage=vertex", "fx.sal"]);
    assert!(!ok && text.contains("unknown `--stage` `vertex`"), "{text}");
    let (ok, _, text) = emit(&tmp, &["emit", "glsl", "--stage=points", "fx.sal"]);
    assert!(!ok && text.contains("shadePoint"), "points stage needs shadePoint: {text}");
}

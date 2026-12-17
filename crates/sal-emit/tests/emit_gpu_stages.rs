//! `sal emit wgsl|glsl --stage=fragment|points`: pure-SAL shader entries wrapped for the
//! `packages/sal-web` `sal-gpu` island. Pins the binding contract `gpu_wgsl.mjs`,
//! `gpu_webgl.mjs` and `gpu_points.mjs` rely on (uniform block, `@group(0)` bindings 0 / 1 / 2,
//! `vs_main` / `fs_main`, `u_meta` / `u_ctrl` / `u_params[16]`, `v_uv`, `a_vert`, the
//! `#pragma sal-fragment` split), the GLSL library emitter, and fail-closed entry contracts.
//! WGSL also goes through Naga when `SAL_NAGA_BIN` / `naga` is available.

mod common;

use common::check_sal;
use sal_emit::emit::{GpuStage, emit_glsl_from_module, emit_glsl_stage_from_module, emit_wgsl_from_module, emit_wgsl_stage_from_module};

const PIXEL: &str = "record GpuPixel\n  r: Float32\n  g: Float32\n  b: Float32\n  a: Float32\nend\n";

/// Every `f32*` builtin, texture reads, `params`, loops, branches, `edit`, `Int32` / `UInt32` math.
const FRAG_FULL: &str = "\
function swirl(edit p: GpuPixel, k: Float32) returns Unit\n  effects none\ndo\n\
  p.r = p.r * k\n  p.g = f32Min(p.g, k)\nend\n\
function hash(n: UInt32) returns UInt32\n  effects none\ndo\n\
  let x: UInt32 = (n ^ (n >> 16)) * 73244475\n  return x ^ (x >> 16)\nend\n\
function shade(u: Float32, v: Float32, time: Float32, aspect: Float32, mx: Float32, my: Float32, down: Float32, preset: Float32, flags: Float32, params: Array<Float32, 64>) returns GpuPixel\n  effects none\ndo\n\
  let dx: Float32 = (u - mx) * aspect\n  let dy: Float32 = v - my\n\
  let d: Float32 = f32Sqrt(dx * dx + dy * dy) + f32Abs(dx)\n\
  let ang: Float32 = f32Atan2(dy, dx)\n\
  let w: Float32 = f32Sin(ang * 3.0 + time) * f32Cos(d * 8.0) + f32Tan(0.25) + f32Ln(1.0 + d) + f32Exp(0.0 - d)\n\
  let q: Float32 = f32Pow(f32Abs(w) + 0.5, 1.5) + f32Floor(preset) + f32Ceil(flags) + f32Trunc(down) + f32Max(u, v)\n\
  let tex: Float32 = gpuSampleR(u, v) + gpuSampleG(u, v) + gpuSampleB(u, v) + gpuSampleA(u, v)\n\
  var acc: Float32 = 0.0\n  var i: Int32 = 0\n\
  while i < 8\n    acc = acc + arrayGet(params, i) * 0.5\n    i = i + 1\n  end\n\
  let h: UInt32 = hash(7 as UInt32)\n\
  var px: GpuPixel = GpuPixel(r: q * 0.1, g: tex, b: acc, a: 1.0)\n\
  if h > (100 as UInt32)\n    swirl(edit px, 0.5)\n  else\n    px.b = px.b + 0.25\n  end\n\
  return px\nend\n";

/// The short 9-argument `shade` without `params` or texture reads.
const FRAG_PLAIN: &str = "\
function shade(u: Float32, v: Float32, time: Float32, aspect: Float32, mx: Float32, my: Float32, down: Float32, preset: Float32, flags: Float32) returns GpuPixel\n  effects none\ndo\n\
  let g: Float32 = 0.5 + 0.5 * f32Sin(time + u * 6.0)\n\
  return GpuPixel(r: u, g: g, b: v, a: 1.0)\nend\n";

const POINTS: &str = "\
record GpuPointOut\n  cx: Float32\n  cy: Float32\n  cz: Float32\n  cw: Float32\n  size: Float32\n  r: Float32\n  g: Float32\n  b: Float32\n  a: Float32\n  sharp: Float32\nend\n\
function shadePoint(x: Float32, y: Float32, z: Float32, w: Float32, time: Float32, aspect: Float32, dpr: Float32, preset: Float32, flags: Float32, params: Array<Float32, 64>) returns GpuPointOut\n  effects none\ndo\n\
  let s: Float32 = f32Sin(time + z)\n  let zoom: Float32 = 1.0 + arrayGet(params, 0)\n\
  return GpuPointOut(cx: x * zoom / aspect, cy: y * zoom, cz: 0.0, cw: 1.0, size: (2.0 + w) * dpr, r: 0.6 + 0.4 * s, g: 0.7, b: 1.0, a: 1.0, sharp: 2.0 + preset + flags)\nend\n\
function shadeDot(dx: Float32, dy: Float32, r: Float32, g: Float32, b: Float32, a: Float32, sharp: Float32) returns GpuPixel\n  effects none\ndo\n\
  let d: Float32 = f32Sqrt(dx * dx + dy * dy)\n  let k: Float32 = f32Max(0.0, 1.0 - d)\n  let f: Float32 = f32Pow(k, sharp) * a\n\
  return GpuPixel(r: r * f, g: g * f, b: b * f, a: f)\nend\n";

fn module(parts: &[&str]) -> sal_core::Module {
    check_sal(&parts.concat())
}

fn wgsl(src: &[&str], stage: GpuStage) -> String {
    let out = emit_wgsl_stage_from_module(&module(src), stage);
    assert!(out.is_ok(), "WGSL {stage:?} emit failed: {out:?}");
    let text = out.unwrap_or_default();
    common::naga_validate_if_available(&text);
    text
}

fn glsl(src: &[&str], stage: GpuStage) -> String {
    let out = emit_glsl_stage_from_module(&module(src), stage);
    assert!(out.is_ok(), "GLSL {stage:?} emit failed: {out:?}");
    out.unwrap_or_default()
}

fn has_all(text: &str, needles: &[&str]) {
    for needle in needles {
        assert!(text.contains(needle), "missing `{needle}`:\n{text}");
    }
}

/// The `gpu_wgsl.mjs` contract: 304-byte uniform block at binding 0, sampler 1, texture 2.
const WGSL_CONTRACT: [&str; 7] = [
    "struct SalUniforms {\n    u_meta: vec4<f32>,\n    u_ctrl: vec4<f32>,\n    u_params: array<vec4<f32>, 16>,\n    u_view: vec4<f32>,\n}",
    "@group(0) @binding(0) var<uniform> sal_uni: SalUniforms;",
    "@vertex\nfn vs_main(@builtin(vertex_index) sal_vid: u32",
    "@fragment\nfn fs_main(sal_in: VsOut) -> @location(0) vec4<f32> {",
    "let sal_m: vec4<f32> = sal_uni.u_meta;",
    "let sal_c: vec4<f32> = sal_uni.u_ctrl;",
    "sal_params[sal_i * 4u + 3u] = sal_q.w;",
];

#[test]
fn emit_wgsl_fragment_matches_gpu_wgsl_mjs() {
    let out = wgsl(&[PIXEL, FRAG_FULL], GpuStage::Fragment);
    has_all(&out, &WGSL_CONTRACT);
    has_all(&out, &[
        "@group(0) @binding(1) var sal_samp: sampler;\n@group(0) @binding(2) var sal_tex: texture_2d<f32>;",
        "let sal_px: GpuPixel = shade(sal_in.sal_uv.x, sal_in.sal_uv.y, sal_m.x, sal_m.y, sal_m.z, sal_m.w, sal_c.x, sal_c.y, sal_c.z, sal_params);",
        "if (sal_fault != 0u) { return vec4<f32>(1.0, 0.0, 1.0, 1.0); }",
        "return vec4<f32>(sal_px.r, sal_px.g, sal_px.b, sal_px.a);",
        "textureSampleLevel(sal_tex, sal_samp, vec2<f32>(u, v), 0.0).a",
        "sqrt(", "abs(", "floor(", "ceil(", "trunc(", "min(", "max(", "sin(", "cos(", "tan(", "exp(", "log(", "atan2(", "pow(",
    ]);
    assert!(!out.contains("@group(1)"), "stage shaders bind everything in group 0:\n{out}");
    // The library form is unchanged (lazy group-1 texture bindings, no entry points).
    let lib = emit_wgsl_from_module(&module(&[PIXEL, FRAG_FULL])).unwrap_or_default();
    assert_eq!(emit_wgsl_stage_from_module(&module(&[PIXEL, FRAG_FULL]), GpuStage::Library).ok(), Some(lib.clone()));
    assert!(lib.contains("@group(1) @binding(0) var sal_tex") && !lib.contains("fs_main"), "{lib}");
}

#[test]
fn emit_wgsl_fragment_without_params_or_texture() {
    let out = wgsl(&[PIXEL, FRAG_PLAIN], GpuStage::Fragment);
    has_all(&out, &WGSL_CONTRACT[..6]);
    has_all(&out, &["= shade(sal_in.sal_uv.x, sal_in.sal_uv.y, sal_m.x, sal_m.y, sal_m.z, sal_m.w, sal_c.x, sal_c.y, sal_c.z);"]);
    for absent in ["sal_tex", "sal_samp", "sal_params", "sal_fault"] {
        assert!(!out.contains(absent), "unexpected `{absent}`:\n{out}");
    }
}

#[test]
fn emit_wgsl_points_matches_gpu_wgsl_mjs() {
    let out = wgsl(&[PIXEL, POINTS], GpuStage::Points);
    has_all(&out, &WGSL_CONTRACT);
    has_all(&out, &[
        "fn vs_main(@builtin(vertex_index) sal_vid: u32, @location(0) sal_vert: vec4<f32>) -> VsOut {",
        "let sal_view: vec4<f32> = sal_uni.u_view;",
        "let sal_pt: GpuPointOut = shadePoint(sal_vert.x, sal_vert.y, sal_vert.z, sal_vert.w, sal_m.x, sal_m.y, sal_c.w, sal_c.y, sal_c.z, sal_params);",
        "f32((0x32u >> sal_vid) & 1u), f32((0x2cu >> sal_vid) & 1u)",
        "sal_pt.cx + sal_corner.x * sal_pt.size * sal_view.z * sal_pt.cw",
        "sal_o.sal_dot = vec2<f32>(sal_corner.x, -sal_corner.y);",
        "= shadeDot(sal_in.sal_dot.x, sal_in.sal_dot.y, sal_in.sal_color.x, sal_in.sal_color.y, sal_in.sal_color.z, sal_in.sal_color.w, sal_in.sal_sharp);",
    ]);
}

#[test]
fn emit_glsl_fragment_matches_gpu_webgl_mjs() {
    let out = glsl(&[PIXEL, FRAG_FULL], GpuStage::Fragment);
    assert!(out.starts_with("#version 300 es\nprecision highp float;\nprecision highp int;\n"), "{out}");
    assert!(!out.contains("#pragma sal-fragment"), "fragment files are one shader:\n{out}");
    has_all(&out, &[
        "uniform vec4 u_meta;\nuniform vec4 u_ctrl;\nuniform vec4 u_params[16];\nuniform highp sampler2D sal_tex;",
        "in vec2 v_uv;\nout vec4 sal_frag_color;",
        "float sal_params[64];",
        "sal_params[sal_i * 4 + 3] = sal_q.w;",
        "GpuPixel sal_px = shade(v_uv.x, v_uv.y, u_meta.x, u_meta.y, u_meta.z, u_meta.w, u_ctrl.x, u_ctrl.y, u_ctrl.z, sal_params);",
        "sal_frag_color = vec4(sal_px.r, sal_px.g, sal_px.b, sal_px.a);",
        "struct GpuPixel {\n    float r;\n    float g;\n    float b;\n    float a;\n};",
        "void swirl(inout GpuPixel p, float k) {",
        "uint sal_fault = 0u;",
        "uint sal_mul_u32(uint a, uint b) {",
        "GpuPixel shade(float u, float v, float time, float aspect, float mx, float my, float down, float preset, float flags, float params[64]) {",
        "swirl(px, 0.5);",
        "textureLod(sal_tex, vec2(u, v), 0.0).r",
        "atan(", "sqrt(", "abs(", "floor(", "ceil(", "trunc(", "min(", "max(", "sin(", "cos(", "tan(", "exp(", "log(", "pow(",
        "while ((i < 8)) {",
    ]);
    for wgsl_only in ["fn ", "var<", "let ", "ptr<", "bitcast", "atan2(", "array<", "loop {", "0i"] {
        assert!(!out.contains(wgsl_only), "WGSL syntax `{wgsl_only}` in GLSL:\n{out}");
    }
}

#[test]
fn emit_glsl_fragment_without_params_or_texture() {
    let out = glsl(&[PIXEL, FRAG_PLAIN], GpuStage::Fragment);
    has_all(&out, &["uniform vec4 u_params[16];\n\nin vec2 v_uv;", "= shade(v_uv.x, v_uv.y, u_meta.x, u_meta.y, u_meta.z, u_meta.w, u_ctrl.x, u_ctrl.y, u_ctrl.z);"]);
    for absent in ["sal_tex", "sal_params", "sal_fault"] {
        assert!(!out.contains(absent), "unexpected `{absent}`:\n{out}");
    }
}

#[test]
fn emit_glsl_points_matches_gpu_points_mjs() {
    let out = glsl(&[PIXEL, POINTS], GpuStage::Points);
    let halves: Vec<&str> = out.split("\n#pragma sal-fragment\n").collect();
    assert_eq!(halves.len(), 2, "exactly one `#pragma sal-fragment` line:\n{out}");
    let (vs, fs) = (halves[0].trim(), halves[1].trim());
    assert!(vs.starts_with("#version 300 es") && fs.starts_with("#version 300 es"), "{out}");
    has_all(vs, &[
        "in vec4 a_vert;",
        "GpuPointOut sal_pt = shadePoint(a_vert.x, a_vert.y, a_vert.z, a_vert.w, u_meta.x, u_meta.y, u_ctrl.w, u_ctrl.y, u_ctrl.z, sal_params);",
        "gl_Position = vec4(sal_pt.cx, sal_pt.cy, sal_pt.cz, sal_pt.cw);",
        "gl_PointSize = sal_pt.size;",
        "out vec4 sal_v_color;",
    ]);
    has_all(fs, &[
        "in vec4 sal_v_color;",
        "vec2 sal_d = gl_PointCoord * 2.0 - 1.0;",
        "GpuPixel sal_px = shadeDot(sal_d.x, sal_d.y, sal_v_color.x, sal_v_color.y, sal_v_color.z, sal_v_color.w, sal_v_sharp);",
        "GpuPixel shadeDot(",
    ]);
}

#[test]
fn emit_glsl_library_escapes_and_checks() {
    let src = "\
record Box\n  input: Int32\n  sample: UInt32\nend\n\
function bump(edit b: Box, d: Int32) returns Int32\n  effects none\ndo\n  b.input = b.input + d\n  return b.input\nend\n\
function main(x: Int32, n: Int32) returns Int32\n  effects none\ndo\n\
  var b: Box = Box(sample: 3 as UInt32, input: x)\n  var sum: Int32 = 0\n\
  for i in 0..n\n    sum = sum + bump(edit b, i) % 7\n  end\n\
  let big: Int32 = -2147483648 as Int32\n\
  return sum + (b.sample as Int32) + (big / (x + 1))\nend\n";
    let out = emit_glsl_from_module(&check_sal(src)).unwrap_or_else(|e| panic!("{e}"));
    assert!(!out.contains("#version"), "a library has no stage prelude:\n{out}");
    has_all(&out, &[
        "struct Box {\n    int sal_escinput;\n    uint sal_escsample;\n};",
        "int sal_escmain(int x, int n) {",
        "int bump(inout Box b, int d) {",
        "sal_construct_Box(",
        "(-2147483647 - 1)",
        "for (;; i = i + 1) {",
        "sal_rem_i32(",
        "sal_u32_to_i32(",
    ]);
}

#[test]
fn stage_entries_fail_closed() {
    let cases: [(&str, GpuStage, &str); 5] = [
        ("function other(x: Float32) returns Float32\n  effects none\ndo\n  return x\nend\n", GpuStage::Fragment, "no function `shade`"),
        ("function shade(u: Float32, v: Float32) returns GpuPixel\n  effects none\ndo\n  return GpuPixel(r: u, g: v, b: 0.0, a: 1.0)\nend\n", GpuStage::Fragment, "takes 2 parameter(s)"),
        (FRAG_PLAIN, GpuStage::Points, "no function `shadePoint`"),
        ("function shade(u: Float32, v: Float32, t: Float32, a: Float32, x: Float32, y: Float32, d: Float32, p: Float32, f: Float32) returns Float32\n  effects none\ndo\n  return u\nend\n", GpuStage::Fragment, "must return a record"),
        ("function vs_main(x: Float32) returns Float32\n  effects none\ndo\n  return x\nend\n", GpuStage::Fragment, "vs_main"),
    ];
    for (body, stage, needle) in cases {
        let src = [PIXEL, body, if needle == "vs_main" { FRAG_PLAIN } else { "" }].concat();
        let m = check_sal(&src);
        let w = emit_wgsl_stage_from_module(&m, stage).err().map(|e| e.to_string()).unwrap_or_default();
        assert!(w.contains(needle) && w.contains("`wgsl`"), "WGSL `{needle}`: {w}");
        if needle != "vs_main" {
            let g = emit_glsl_stage_from_module(&m, stage).err().map(|e| e.to_string()).unwrap_or_default();
            assert!(g.contains(needle) && g.contains("`glsl`"), "GLSL `{needle}`: {g}");
        }
    }
    let bits = check_sal("function pc(x: Int32) returns Int32\n  effects none\ndo\n  return popCount(x) as Int32\nend\n");
    assert!(emit_glsl_from_module(&bits).is_err(), "GLSL ES 3.00 has no bitCount");
    assert_eq!(GpuStage::parse("compute"), Some(GpuStage::Library));
    assert_eq!(GpuStage::parse("points").map(GpuStage::name), Some("points"));
    assert_eq!(GpuStage::parse("vertex"), None);
}

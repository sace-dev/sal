//! Pure-SAL GPU stage entries for the `packages/sal-web` `sal-gpu` island: [`GpuStage`], the
//! `shade` / `shadePoint` / `shadeDot` entry contracts, and the WebGPU stage wrappers matching
//! `gpu_wgsl.mjs` (GLSL wrappers matching `gpu_webgl.mjs` live in `glsl.rs`).
//!
//! Binding contract (one 304-byte uniform buffer, float offsets): `u_meta` 0..4 = (time, aspect,
//! mx, my), `u_ctrl` 4..8 = (down, preset, flags, dpr), `u_params[16]` 8..72 (the sim's 64
//! params), `u_view` 72..76 = (width, height, 1 / width, 1 / height) in canvas pixels. WGSL:
//! `@group(0) @binding(0)` uniform `sal_uni`, `@binding(1)` `sal_samp`, `@binding(2)` `sal_tex`
//! (the last two only when a `gpuSample*` read occurs); entry points `vs_main` / `fs_main`.
//!
//! * Fragment: `shade(u, v, time, aspect, mx, my, down, preset, flags[, params]) -> {r, g, b, a}`
//!   per pixel of a full-screen triangle (`u`, `v` in `0..1`, origin bottom-left).
//! * Points: `shadePoint(x, y, z, w, time, aspect, dpr, preset, flags[, params]) -> {cx, cy, cz,
//!   cw, size, r, g, b, a, sharp}` per `vec4` instance (clip position, diameter in canvas pixels;
//!   keep `0 <= cz <= cw`), then `shadeDot(dx, dy, r, g, b, a, sharp) -> {r, g, b, a}` per sprite
//!   fragment (`dx`, `dy` in `-1..1`, `dy` growing downward like `gl_PointCoord`), added onto the
//!   faded previous frame. A fault (checked arithmetic, contract) paints magenta (fragment) or
//!   drops the point.

use super::glsl_syntax::GpuLang;
use super::wgsl_check::wgsl_occupied_names;
use super::wgsl_rt::emit_wgsl_helpers;
use super::{GpuParts, TARGET, emit_wgsl_from_module, gpu_lower, gpu_module_parts};
use crate::emit::mir_common::topo_fn_order;
use crate::emit::{EmitError, unsupported};
use sal_core::ast::{Module, ParamMode};
use sal_mir::mir::{MirFunction, MirModule, MirRecord, MirType};

/// What `sal emit wgsl|glsl --stage=...` prints around the module.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum GpuStage {
    /// Functions only (`emit_wgsl_from_module` output; `compute` is an alias).
    #[default]
    Library,
    /// Full-screen fragment shader around `shade`.
    Fragment,
    /// Instanced point sprites around `shadePoint` + `shadeDot`.
    Points,
}

impl GpuStage {
    /// `library` / `compute`, `fragment`, `points`.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "library" | "compute" => Some(Self::Library),
            "fragment" => Some(Self::Fragment),
            "points" => Some(Self::Points),
            _ => None,
        }
    }

    /// The canonical stage name (`library`, `fragment`, `points`).
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::Library => "library",
            Self::Fragment => "fragment",
            Self::Points => "points",
        }
    }
}

/// A validated stage entry: the function, whether it takes the 64 `params`, and its result.
pub(super) struct GpuEntry<'m> {
    pub(super) func: &'m MirFunction,
    pub(super) params: bool,
    pub(super) out: &'m MirRecord,
}

/// `GpuPixel` fields.
pub(super) const PIXEL_FIELDS: [&str; 4] = ["r", "g", "b", "a"];

/// `GpuPointOut` fields.
const POINT_FIELDS: [&str; 10] = ["cx", "cy", "cz", "cw", "size", "r", "g", "b", "a", "sharp"];

const SHADE_SIG: &str = "function shade(u, v, time, aspect, mx, my, down, preset, flags: Float32[, params: Array<Float32, 64>]) returns GpuPixel";
const POINT_SIG: &str = "function shadePoint(x, y, z, w, time, aspect, dpr, preset, flags: Float32[, params: Array<Float32, 64>]) returns GpuPointOut";
const DOT_SIG: &str = "function shadeDot(dx, dy, r, g, b, a, sharp: Float32) returns GpuPixel";

/// The unique function `name` (or `<namespace>::name`) of `mir`, checked against its contract:
/// `scalars` by-value `Float32` parameters, an optional trailing `Array<Float32, 64>` when
/// `allow_params`, and a record result whose fields are exactly `fields`, all `Float32`.
fn gpu_entry<'m>(mir: &'m MirModule, name: &str, (scalars, fields, allow_params, sig): (usize, &[&str], bool, &str)) -> Result<GpuEntry<'m>, EmitError> {
    let bad = |why: String| unsupported(TARGET, format!("GPU stage entry `{sig}`: {why}"));
    let suffix = format!("::{name}");
    let mut found = mir.functions.iter().filter(|f| f.name == name || f.name.ends_with(&suffix));
    let func = found.next().ok_or_else(|| bad(format!("no function `{name}`")))?;
    if found.next().is_some() {
        return Err(bad(format!("more than one function `{name}`")));
    }
    let params = func.params.len() == scalars + 1;
    if func.params.len() != scalars && !(allow_params && params) {
        return Err(bad(format!("`{name}` takes {} parameter(s)", func.params.len())));
    }
    for (i, p) in func.params.iter().enumerate() {
        let want = if i < scalars { MirType::Float32 } else { MirType::Array(Box::new(MirType::Float32), 64) };
        if p.ty != want || p.mode == ParamMode::Edit {
            return Err(bad(format!("parameter `{}` must be a by-value `{}`", p.name, if i < scalars { "Float32" } else { "Array<Float32, 64>" })));
        }
    }
    let MirType::Record(rec) = &func.ret else { return Err(bad(format!("`{name}` must return a record"))) };
    let out = mir.records.get(rec).ok_or_else(|| bad(format!("unknown record `{rec}`")))?;
    let exact = out.fields.len() == fields.len() && fields.iter().all(|n| out.fields.iter().any(|f| f.name == *n && f.ty == MirType::Float32));
    if !exact {
        return Err(bad(format!("record `{rec}` must have exactly the `Float32` fields {}", fields.join(", "))));
    }
    Ok(GpuEntry { func, params, out })
}

/// The validated entries of `stage`: `[shade]` (fragment) or `[shadePoint, shadeDot]` (points).
// @sace-calls gpu_entry
pub(super) fn gpu_stage_entries(mir: &MirModule, stage: GpuStage) -> Result<Vec<GpuEntry<'_>>, EmitError> {
    match stage {
        GpuStage::Library => Ok(Vec::new()),
        GpuStage::Fragment => Ok(vec![gpu_entry(mir, "shade", (9, &PIXEL_FIELDS, true, SHADE_SIG))?]),
        GpuStage::Points => Ok(vec![gpu_entry(mir, "shadePoint", (9, &POINT_FIELDS, true, POINT_SIG))?, gpu_entry(mir, "shadeDot", (7, &PIXEL_FIELDS, false, DOT_SIG))?]),
    }
}

// @sace-calls ident
/// `var.f0, var.f1, ...` for `names` of `entry`'s result record, spelled for `lang`.
pub(super) fn gpu_fields(lang: GpuLang, entry: &GpuEntry<'_>, var: &str, names: &[&str]) -> String {
    debug_assert!(names.iter().all(|n| entry.out.fields.iter().any(|f| f.name == *n)));
    names.iter().map(|n| format!("{var}.{}", lang.ident(n))).collect::<Vec<_>>().join(", ")
}

/// `shade` arguments: `uv.x, uv.y, meta.xyzw, ctrl.xyz[, sal_params]`.
pub(super) fn gpu_shade_args(uv: &str, meta: &str, ctrl: &str, params: bool) -> String {
    let extra = if params { ", sal_params" } else { "" };
    format!("{uv}.x, {uv}.y, {meta}.x, {meta}.y, {meta}.z, {meta}.w, {ctrl}.x, {ctrl}.y, {ctrl}.z{extra}")
}

/// `shadePoint` arguments: `vert.xyzw, time, aspect, dpr, preset, flags[, sal_params]`.
pub(super) fn gpu_point_args(vert: &str, meta: &str, ctrl: &str, params: bool) -> String {
    let extra = if params { ", sal_params" } else { "" };
    format!("{vert}.x, {vert}.y, {vert}.z, {vert}.w, {meta}.x, {meta}.y, {ctrl}.w, {ctrl}.y, {ctrl}.z{extra}")
}

/// WGSL names the stage wrapper declares at module scope (a user declaration may not take one).
const WGSL_STAGE_GLOBALS: [&str; 7] = ["vs_main", "fs_main", "VsOut", "SalUniforms", "sal_uni", "sal_tex", "sal_samp"];

/// The `gpu_wgsl.mjs` uniform block at `@group(0) @binding(0)`.
const WGSL_UNIFORMS: &str = "struct SalUniforms {\n    u_meta: vec4<f32>,\n    u_ctrl: vec4<f32>,\n    u_params: array<vec4<f32>, 16>,\n    u_view: vec4<f32>,\n}\n\n@group(0) @binding(0) var<uniform> sal_uni: SalUniforms;\n\n";

/// The `gpu_wgsl.mjs` texture bindings (bound only when `texW` / `texH` are set).
const WGSL_STAGE_TEXTURE: &str = "@group(0) @binding(1) var sal_samp: sampler;\n@group(0) @binding(2) var sal_tex: texture_2d<f32>;\n\n";

/// Unpacks `u_params[16]` into `var sal_params: array<f32, 64>`.
const WGSL_PARAMS: &str = "    var sal_params: array<f32, 64>;\n    for (var sal_i: u32 = 0u; sal_i < 16u; sal_i = sal_i + 1u) {\n        let sal_q: vec4<f32> = sal_uni.u_params[sal_i];\n        sal_params[sal_i * 4u] = sal_q.x;\n        sal_params[sal_i * 4u + 1u] = sal_q.y;\n        sal_params[sal_i * 4u + 2u] = sal_q.z;\n        sal_params[sal_i * 4u + 3u] = sal_q.w;\n    }\n";

/// Full-screen triangle vertex stage (`uv` = `p`, origin bottom-left like `gpu_webgl.mjs`).
const WGSL_FULLSCREEN_VS: &str = "struct VsOut {\n    @builtin(position) sal_pos: vec4<f32>,\n    @location(0) sal_uv: vec2<f32>,\n}\n\n@vertex\nfn vs_main(@builtin(vertex_index) sal_vid: u32) -> VsOut {\n    let sal_p = vec2<f32>(f32((sal_vid << 1u) & 2u), f32(sal_vid & 2u));\n    var sal_o: VsOut;\n    sal_o.sal_pos = vec4<f32>(sal_p * 2.0 - 1.0, 0.0, 1.0);\n    sal_o.sal_uv = sal_p;\n    return sal_o;\n}\n\n";

// @sace-calls fault_var
// @sace-calls fn_ident
/// `@fragment fn fs_main` calling `shade` per pixel.
// @sace-calls gpu_shade_args
// @sace-calls gpu_fields
fn wgsl_fragment_entry(parts: &GpuParts, shade: &GpuEntry<'_>) -> String {
    let lang = GpuLang::Wgsl;
    let params = if shade.params { WGSL_PARAMS } else { "" };
    let args = gpu_shade_args("sal_in.sal_uv", "sal_m", "sal_c", shade.params);
    let fault = if parts.fault_var() { "    if (sal_fault != 0u) { return vec4<f32>(1.0, 0.0, 1.0, 1.0); }\n" } else { "" };
    format!(
        "{WGSL_FULLSCREEN_VS}@fragment\nfn fs_main(sal_in: VsOut) -> @location(0) vec4<f32> {{\n{params}    let sal_m: vec4<f32> = sal_uni.u_meta;\n    let sal_c: vec4<f32> = sal_uni.u_ctrl;\n    let sal_px: {} = {}({args});\n{fault}    return vec4<f32>({});\n}}\n",
        lang.fn_ident(&shade.out.name),
        lang.fn_ident(&shade.func.name),
        gpu_fields(lang, shade, "sal_px", &PIXEL_FIELDS),
    )
}

// @sace-calls fault_var
// @sace-calls fn_ident
// @sace-calls ident
/// Instanced quad (`draw(6, count)`, `vec4` per instance) around `shadePoint` + `shadeDot`.
// @sace-calls gpu_point_args
// @sace-calls gpu_fields
fn wgsl_points_entry(parts: &GpuParts, point: &GpuEntry<'_>, dot: &GpuEntry<'_>) -> String {
    let lang = GpuLang::Wgsl;
    let params = if point.params { WGSL_PARAMS } else { "" };
    let args = gpu_point_args("sal_vert", "sal_m", "sal_c", point.params);
    let f = |name: &str| format!("sal_pt.{}", lang.ident(name));
    let (cx, cy, cz, cw, size) = (f("cx"), f("cy"), f("cz"), f("cw"), f("size"));
    let (vs_fault, fs_fault) = if parts.fault_var() {
        ("    if (sal_fault != 0u) { sal_o.sal_pos = vec4<f32>(2.0, 2.0, 2.0, 1.0); }\n", "    if (sal_fault != 0u) { return vec4<f32>(0.0); }\n")
    } else {
        ("", "")
    };
    let head = "struct VsOut {\n    @builtin(position) sal_pos: vec4<f32>,\n    @location(0) sal_dot: vec2<f32>,\n    @location(1) sal_color: vec4<f32>,\n    @location(2) sal_sharp: f32,\n}\n\n";
    let vs = format!(
        "@vertex\nfn vs_main(@builtin(vertex_index) sal_vid: u32, @location(0) sal_vert: vec4<f32>) -> VsOut {{\n{params}    let sal_m: vec4<f32> = sal_uni.u_meta;\n    let sal_c: vec4<f32> = sal_uni.u_ctrl;\n    let sal_view: vec4<f32> = sal_uni.u_view;\n    let sal_pt: {} = {}({args});\n    let sal_corner = vec2<f32>(f32((0x32u >> sal_vid) & 1u), f32((0x2cu >> sal_vid) & 1u)) * 2.0 - 1.0;\n    var sal_o: VsOut;\n    sal_o.sal_pos = vec4<f32>({cx} + sal_corner.x * {size} * sal_view.z * {cw}, {cy} + sal_corner.y * {size} * sal_view.w * {cw}, {cz}, {cw});\n    sal_o.sal_dot = vec2<f32>(sal_corner.x, -sal_corner.y);\n    sal_o.sal_color = vec4<f32>({});\n    sal_o.sal_sharp = {};\n{vs_fault}    return sal_o;\n}}\n\n",
        lang.fn_ident(&point.out.name),
        lang.fn_ident(&point.func.name),
        gpu_fields(lang, point, "sal_pt", &PIXEL_FIELDS),
        f("sharp"),
    );
    let fs = format!(
        "@fragment\nfn fs_main(sal_in: VsOut) -> @location(0) vec4<f32> {{\n    let sal_px: {} = {}(sal_in.sal_dot.x, sal_in.sal_dot.y, sal_in.sal_color.x, sal_in.sal_color.y, sal_in.sal_color.z, sal_in.sal_color.w, sal_in.sal_sharp);\n{fs_fault}    return vec4<f32>({});\n}}\n",
        lang.fn_ident(&dot.out.name),
        lang.fn_ident(&dot.func.name),
        gpu_fields(lang, dot, "sal_px", &PIXEL_FIELDS),
    );
    format!("{head}{vs}{fs}")
}

// @sace-calls name
/// Emit `module` as WGSL for `stage`: [`GpuStage::Library`] is exactly [`emit_wgsl_from_module`];
/// the other stages add the `gpu_wgsl.mjs` bindings and `vs_main` / `fs_main` entry points.
///
/// # Errors
/// [`EmitError::Unsupported`] for constructs outside the WGSL subset, a missing or mistyped stage
/// entry, or a user declaration named like a stage global (`vs_main`, `sal_uni`, ...).
/// Stage shaders keep every runtime check (`--proofs` covers [`super::emit_wgsl_with_proofs`]).
// @sace-calls emit_wgsl_from_module
// @sace-calls gpu_lower
// @sace-calls gpu_stage_entries
// @sace-calls wgsl_occupied_names
// @sace-calls gpu_module_parts
// @sace-calls emit_wgsl_helpers
// @sace-calls wgsl_fragment_entry
// @sace-calls wgsl_points_entry
pub fn emit_wgsl_stage_from_module(module: &Module, stage: GpuStage) -> Result<String, EmitError> {
    if stage == GpuStage::Library {
        return emit_wgsl_from_module(module);
    }
    let mir = gpu_lower(module)?;
    let entries = gpu_stage_entries(&mir, stage)?;
    let occupied = wgsl_occupied_names(&mir);
    if let Some(name) = WGSL_STAGE_GLOBALS.iter().find(|g| occupied.contains(**g)) {
        return Err(unsupported(TARGET, format!("a declaration named `{name}` in a {} stage shader (reserved for the stage wrapper)", stage.name())));
    }
    let order = topo_fn_order(&mir, TARGET)?;
    let parts = gpu_module_parts(&mir, &order, GpuLang::Wgsl)?;
    let mut out = format!("// Generated by SAL — WGSL {} stage for packages/sal-web gpu_wgsl.mjs\n\n", stage.name());
    emit_wgsl_helpers(&mut out, &parts.helpers, parts.fault)?;
    out.push_str(WGSL_UNIFORMS);
    if parts.uses_tex {
        out.push_str(WGSL_STAGE_TEXTURE);
    }
    out.push_str(&parts.body);
    match entries.as_slice() {
        [shade] => out.push_str(&wgsl_fragment_entry(&parts, shade)),
        [point, dot] => out.push_str(&wgsl_points_entry(&parts, point, dot)),
        _ => return Err(unsupported(TARGET, format!("GPU stage `{}`", stage.name()))),
    }
    Ok(out)
}

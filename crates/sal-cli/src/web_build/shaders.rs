//! `web.shaders`: every pure-SAL GPU shader compiles on its own (its single `.sal` file, checked
//! and resolved for the WGSL target profile both shading languages share) to `shaders/<name>.wgsl` (WebGPU)
//! and `shaders/<name>.glsl` (WebGL2), wrapped for its `stage` exactly as `packages/sal-web`
//! `gpu_wgsl.mjs` / `gpu_webgl.mjs` bind them. Fail-closed: a source outside the workspace root,
//! a diagnostic, a non-GPU-compatible symbol or a bad entry contract aborts the build.

use crate::manifest::web::WebShader;
use sal_codegen::emit::{emit_glsl_stage_from_module, emit_wgsl_stage_from_module};
use sal_core::TargetId;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// One compiled shader: WGSL + GLSL ES 3.00 text and its stage name.
pub(crate) struct ShaderUnit {
    pub(crate) wgsl: String,
    pub(crate) glsl: String,
    pub(crate) stage: &'static str,
}

// @sace-calls name
// @sace-calls resolve_contained_path
// @sace-calls read_source_file
// @sace-calls strip_bom
// @sace-calls parse_module
// @sace-calls check_module
// @sace-calls resolve_module_for_target_cow
// @sace-calls emit_wgsl_stage_from_module
// @sace-calls emit_glsl_stage_from_module
/// Compiles web shader `name` from its single source file (resolved inside `root`, never merged
/// with the app sources); returns the unit and the canonical source path.
fn compile_shader(root: &Path, name: &str, shader: &WebShader) -> Result<(ShaderUnit, PathBuf), String> {
    let ctx = format!("web shader `{name}`");
    let file = &shader.entry;
    let path = crate::manifest::resolve_contained_path(root, file, &format!("{ctx}: entry"))?;
    let text = crate::source::read_source_file(&path).map_err(|e| format!("{ctx}: `{file}`: {e}"))?;
    let module = sal_core::parse_module(sal_core::lexer::strip_bom(&text)).map_err(|e| format!("{ctx}: {file}:{}:{}: parse error: {}", e.line, e.col, e.message))?;
    if let Err(err) = sal_core::check_module(&module) {
        let diags: Vec<String> = err.diagnostics.iter().map(|d| format!("{file}:{}:{}: `{}`: {}", d.line, d.col, d.symbol, d.message)).collect();
        return Err(format!("{ctx}: check failed:\n  {}", diags.join("\n  ")));
    }
    let resolved = sal_core::resolve_module_for_target_cow(&module, TargetId::Wgsl);
    let stage = shader.stage;
    let wgsl = emit_wgsl_stage_from_module(resolved.as_ref(), stage).map_err(|e| format!("{ctx}: {e}"))?;
    let glsl = emit_glsl_stage_from_module(resolved.as_ref(), stage).map_err(|e| format!("{ctx}: {e}"))?;
    Ok((ShaderUnit { wgsl, glsl, stage: stage.name() }, path))
}

// @sace-calls compile_shader
/// Compiles every `web.shaders` entry; each source path is added to `protected`.
pub(super) fn compile_shaders(root: &Path, shaders: &BTreeMap<String, WebShader>, protected: &mut Vec<PathBuf>) -> Result<BTreeMap<String, ShaderUnit>, String> {
    let mut out = BTreeMap::new();
    for (name, shader) in shaders {
        let (unit, path) = compile_shader(root, name, shader)?;
        protected.push(path);
        out.insert(name.clone(), unit);
    }
    Ok(out)
}

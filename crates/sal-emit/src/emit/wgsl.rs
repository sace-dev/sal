//! WebGPU Shading Language (WGSL) GPU compute emitter, printed directly from `SAL-MIR`:
//! [`lower_for_emit`] + WGSL front checks + [`gate_mir`] (32-bit scalars, `bool`, structs and
//! fixed arrays; no recursion, effects, choices, externs, strings, decimals, or containers).
//! Checked arithmetic, casts, shift / rotate counts, indices, contracts, and asserts set the
//! module-scope `sal_fault` flag, which the host reports as a trap.

use wgsl_rt::{WgslHelper, emit_wgsl_helpers, wgsl_helper_faults};
use wgsl_stmt::{WGSL_POLL_MARK, wgsl_emit_stmt, wgsl_fault_poll_text};

#[path = "wgsl_call.rs"]
mod wgsl_call;

#[path = "wgsl_check.rs"]
mod wgsl_check;

#[path = "wgsl_edit.rs"]
mod wgsl_edit;

#[path = "wgsl_expr.rs"]
mod wgsl_expr;

#[path = "wgsl_narrow.rs"]
mod wgsl_narrow;

#[path = "wgsl_proofs.rs"]
mod wgsl_proofs;

#[path = "wgsl_rt.rs"]
mod wgsl_rt;

#[path = "wgsl_stmt.rs"]
mod wgsl_stmt;

#[path = "glsl.rs"]
mod glsl;

#[path = "glsl_syntax.rs"]
mod glsl_syntax;

#[path = "gpu_stage.rs"]
mod gpu_stage;

pub use glsl::{emit_glsl_from_module, emit_glsl_stage_from_module};
pub use gpu_stage::{GpuStage, emit_wgsl_stage_from_module};
pub use wgsl_proofs::{WgslProvedEmit, emit_wgsl_with_proofs};

use super::EmitError;
use super::common::unsupported;
use super::common::check_module_ast_aliasing;
use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_ident_mangle, topo_fn_order, topo_type_order};
use sal_core::targets::TargetId;
use sal_mir::elide::ProvedNodes;
use sal_mir::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use sal_core::ast::{Module, ParamMode};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use glsl_syntax::{GpuLang, glsl_fn_head, glsl_occupied_names};
use wgsl_check::{wgsl_occupied_names, wgsl_precheck, wgsl_reject_zero_arrays, wgsl_type_of};
use wgsl_edit::{WgslWrappers, wgsl_ident};
use wgsl_expr::{WgslModule, wgsl_start_function};
use wgsl_narrow::wgsl_narrow_literals;

const TARGET: &str = "wgsl";

/// Module-scope bindings every `gpuSample*` read samples through: a filterable 2D `f32` texture
/// and its sampler in bind group 1 (group 0 stays free for the host's storage buffers).
const WGSL_TEXTURE_BINDINGS: &str = "@group(1) @binding(0) var sal_tex: texture_2d<f32>;\n@group(1) @binding(1) var sal_samp: sampler;\n\n";

/// WGSL identifier of a function or record (qualified names mangled, reserved words escaped).
// @sace-calls mir_ident_mangle
// @sace-calls wgsl_ident
fn wgsl_fn_ident(name: &str) -> String {
    wgsl_ident(&mir_ident_mangle(name))
}

/// WGSL name of a user `SAL-MIR` local; `None` for `$` compiler temporaries (they get fresh
/// `sal_temp<n>` names). Contract snapshots `old` / `old.<n>` become `sal_old_<n>`, `ensures`
/// result bindings `result` / `result.<n>` become `sal_res` / `sal_res_<n>`, and a shadowing
/// `x.<n>` becomes `x_sal<n>` (with `x` escaped by `wgsl_ident`).
// @sace-calls wgsl_ident
fn wgsl_local_name(name: &str) -> Option<String> {
    if name.starts_with('$') {
        return None;
    }
    let (base, n) = name.rsplit_once('.').map_or((name, None), |(b, n)| (b, Some(n)));
    Some(match (base, n) {
        ("old", n) => format!("sal_old_{}", n.unwrap_or("0")),
        ("result", None) => "sal_res".to_string(),
        ("result", Some(n)) => format!("sal_res_{n}"),
        (b, None) => wgsl_ident(b),
        (b, Some(n)) => format!("{}_sal{n}", wgsl_ident(b)),
    })
}

/// `func`'s body without the `return;` that `SAL-MIR` appends to a `Unit` function's fallthrough
/// (WGSL falls off the end of a void function the same way).
fn wgsl_body_without_final_unit_return(func: &MirFunction) -> &[MirStmt] {
    match func.body.split_last() {
        Some((MirStmt::Return(None), init)) if func.ret == MirType::Unit => init,
        Some((MirStmt::Return(Some(MirExpr { ty: MirType::Unit, kind: MirExprKind::Zero | MirExprKind::Local(_) })), init)) => init,
        _ => &func.body,
    }
}

/// WGSL `fn name(params) -> ret {` for `func`.
// @sace-calls wgsl_type_of
// @sace-calls wgsl_local_name
// @sace-calls wgsl_fn_ident
fn wgsl_fn_head(func: &MirFunction) -> Result<String, EmitError> {
    let ret = if func.ret == MirType::Unit { String::new() } else { format!(" -> {}", wgsl_type_of(&func.ret)?) };
    let mut params = Vec::with_capacity(func.params.len());
    for p in &func.params {
        let ty = wgsl_type_of(&p.ty)?;
        let name = wgsl_local_name(&p.name).ok_or_else(|| unsupported(TARGET, format!("parameter `{}`", p.name)))?;
        params.push(if p.mode == ParamMode::Edit { format!("{name}: ptr<function, {ty}>") } else { format!("{name}: {ty}") });
    }
    Ok(format!("fn {}({}){ret} {{\n", wgsl_fn_ident(&func.name), params.join(", ")))
}

/// `fn name(params) -> ret { body }` (GLSL: `ret name(params) { body }`), preceded by any
/// wrapper it registered first.
// @sace-calls wgsl_fn_head
// @sace-calls glsl_fn_head
// @sace-calls wgsl_start_function
// @sace-calls wgsl_emit_stmt
// @sace-calls wgsl_body_without_final_unit_return
// @sace-calls emit_pending
// @sace-calls wgsl_fault_poll_text
fn wgsl_emit_function(out: &mut String, mir: &MirModule, func: &MirFunction, state: &mut WgslModule) -> Result<(), EmitError> {
    let lang = state.lang;
    let mut code = if lang == GpuLang::Glsl { glsl_fn_head(func)? } else { wgsl_fn_head(func)? };
    let may_fault = {
        let mut f = wgsl_start_function(mir, func, state);
        for stmt in wgsl_body_without_final_unit_return(func) {
            wgsl_emit_stmt(&mut code, stmt, 4, &mut f)?;
        }
        f.may_fault
    };
    // Loop heads poll `sal_fault` only in a function that can fault, so a fault never spins a
    // loop whose operands the faulting check zeroed.
    let poll = if may_fault { Some(wgsl_fault_poll_text(lang, mir, &func.ret)?) } else { None };
    code = code.lines().filter_map(|line| match (line.find(WGSL_POLL_MARK), &poll) {
        (None, _) => Some(format!("{line}\n")),
        (Some(at), Some(poll)) => Some(format!("{}{poll}\n", &line[..at])),
        (Some(_), None) => None,
    }).collect();
    if may_fault {
        state.fault = true;
        state.faulting.insert(func.name.clone());
    }
    code.push_str("}\n\n");
    state.wrappers.emit_pending(out);
    out.push_str(&code);
    Ok(())
}

/// A printed GPU module before its dialect-specific prologue: the struct + function `body`,
/// the runtime helpers it calls, and whether anything writes `sal_fault` or samples `sal_tex`.
struct GpuParts {
    body: String,
    helpers: BTreeSet<WgslHelper>,
    fault: bool,
    uses_tex: bool,
}

impl GpuParts {
    /// The module declares `sal_fault` (see `write_wgsl_helpers`).
    // @sace-calls wgsl_helper_faults
    fn fault_var(&self) -> bool {
        self.fault || self.helpers.iter().any(|&h| wgsl_helper_faults(h))
    }
}

/// Unit aliases (WGSL only), structs (each after the structs it holds by value), then
/// functions callee-first (both in lexical Kahn order, so declaration order never changes the
/// output).
// @sace-calls wgsl_ident
// @sace-calls wgsl_type_of
// @sace-calls topo_type_order
// @sace-calls wgsl_occupied_names
// @sace-calls glsl_occupied_names
// @sace-calls with_reserved
// @sace-calls wgsl_emit_function
// @sace-calls ident
// @sace-calls fn_ident
// @sace-calls decl
fn gpu_module_parts_proved(mir: &MirModule, order: &[&MirFunction], lang: GpuLang, proved: ProvedNodes) -> Result<GpuParts, EmitError> {
    let mut body = String::new();
    for (name, base) in mir.units.iter().filter(|_| lang == GpuLang::Wgsl) {
        let _ = writeln!(body, "alias {} = {};\n", wgsl_ident(name), wgsl_type_of(base)?);
    }
    for (name, is_choice) in topo_type_order(mir, TARGET)? {
        let Some(record) = mir.records.get(name).filter(|_| !is_choice) else { continue };
        let _ = writeln!(body, "struct {} {{", lang.fn_ident(&record.name));
        for field in &record.fields {
            let line = match lang {
                GpuLang::Wgsl => format!("{}: {},", wgsl_ident(&field.name), wgsl_type_of(&field.ty)?),
                GpuLang::Glsl => format!("{};", lang.decl(false, &lang.ident(&field.name), &field.ty)?),
            };
            let _ = writeln!(body, "    {line}");
        }
        body.push_str(if lang == GpuLang::Glsl { "};\n\n" } else { "}\n\n" });
    }
    let occupied = if lang == GpuLang::Glsl { glsl_occupied_names(mir) } else { wgsl_occupied_names(mir) };
    let wrappers = WgslWrappers::with_reserved(occupied);
    let mut state = WgslModule { helpers: BTreeSet::new(), wrappers, fault: false, faulting: BTreeSet::new(), uses_tex: false, lang, proved };
    for func in order {
        wgsl_emit_function(&mut body, mir, func, &mut state)?;
    }
    Ok(GpuParts { body, helpers: state.helpers, fault: state.fault, uses_tex: state.uses_tex })
}

/// [`gpu_module_parts_proved`] with every runtime check kept (no certified nodes).
// @sace-calls gpu_module_parts_proved
fn gpu_module_parts(mir: &MirModule, order: &[&MirFunction], lang: GpuLang) -> Result<GpuParts, EmitError> {
    gpu_module_parts_proved(mir, order, lang, ProvedNodes::new())
}

/// Header, runtime helpers, lazy texture bindings, then the module; the checks of `proved`
/// nodes are dropped, and so is every helper (and `sal_fault`) nothing uses any more.
// @sace-calls gpu_module_parts_proved
// @sace-calls emit_wgsl_helpers
fn emit_wgsl_module(mir: &MirModule, order: &[&MirFunction], proved: ProvedNodes) -> Result<String, EmitError> {
    let parts = gpu_module_parts_proved(mir, order, GpuLang::Wgsl, proved)?;
    let mut out = String::from("// Generated by SAL Stage 0 — WebGPU Shading Language (WGSL) GPU compute subset\n\n");
    emit_wgsl_helpers(&mut out, &parts.helpers, parts.fault)?;
    if parts.uses_tex {
        out.push_str(WGSL_TEXTURE_BINDINGS);
    }
    out.push_str(&parts.body);
    Ok(out)
}

/// Emit `module` as a WGSL compute library from its `SAL-MIR`.
///
/// # Errors
/// [`EmitError::Unsupported`] for any construct outside the WGSL GPU subset.
// @sace-calls wgsl_pipeline
pub fn emit_wgsl_from_module(module: &Module) -> Result<String, EmitError> {
    wgsl_pipeline(module)
}

/// Zero-length arrays, aliased call arguments, `SAL-MIR` lowering, literal narrowing, the WGSL
/// pre-checks, callee-first order, [`gate_mir`], then printing.
// @sace-calls gpu_lower
// @sace-calls topo_fn_order
// @sace-calls emit_wgsl_module
fn wgsl_pipeline(module: &Module) -> Result<String, EmitError> {
    let mir = gpu_lower(module)?;
    let order = topo_fn_order(&mir, TARGET)?;
    emit_wgsl_module(&mir, &order, ProvedNodes::new())
}

/// The checked GPU `SAL-MIR` of `module` (shared by WGSL and GLSL, which have the same subset).
// @sace-calls wgsl_reject_zero_arrays
// @sace-calls check_module_ast_aliasing
// @sace-calls lower_for_emit
// @sace-calls wgsl_narrow_literals
// @sace-calls gate_mir
// @sace-calls wgsl_precheck
fn gpu_lower(module: &Module) -> Result<MirModule, EmitError> {
    wgsl_reject_zero_arrays(module)?;
    check_module_ast_aliasing(module, TARGET)?;
    let mut mir = lower_for_emit(module, TARGET)?;
    wgsl_narrow_literals(&mut mir);
    gate_mir(&mir, TARGET, &MirTargetFeatures::from_target(TargetId::Wgsl))?;
    wgsl_precheck(&mir)?;
    Ok(mir)
}

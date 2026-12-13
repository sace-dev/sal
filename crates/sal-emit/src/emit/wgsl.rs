//! WebGPU Shading Language (WGSL) GPU compute emitter, printed directly from `SAL-MIR`:
//! [`lower_for_emit`] + WGSL front checks + [`gate_mir`] (32-bit scalars, `bool`, structs and
//! fixed arrays; no recursion, effects, choices, externs, strings, decimals, or containers).
//! Checked arithmetic, casts, shift / rotate counts, indices, contracts, and asserts set the
//! module-scope `sal_fault` flag, which the host reports as a trap.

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

#[path = "wgsl_rt.rs"]
mod wgsl_rt;

#[path = "wgsl_stmt.rs"]
mod wgsl_stmt;

use super::EmitError;
use super::common::unsupported;
use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_ident_mangle};
use sal_mir::mir::{MirExpr, MirExprKind, MirFunction, MirModule, MirStmt, MirType};
use sal_core::ast::{Item, Module, ParamMode};
use std::collections::BTreeSet;
use std::fmt::Write as _;
use wgsl_check::{wgsl_function_order, wgsl_occupied_names, wgsl_precheck, wgsl_record_order, wgsl_reject_aliased_calls, wgsl_reject_zero_arrays, wgsl_type_of};
use wgsl_edit::{WgslWrappers, wgsl_ident};
use wgsl_expr::{WgslModule, wgsl_start_function};
use wgsl_narrow::wgsl_narrow_literals;
use wgsl_rt::emit_wgsl_helpers;
use wgsl_stmt::{WGSL_POLL_MARK, wgsl_emit_stmt, wgsl_fault_poll_text};

const TARGET: &str = "wgsl";

/// The strict GPU subset: no 64-bit scalars, decimals, strings, bytes, payload choices,
/// `match`, recursion, effects, structural hashes, slices, `Own`, containers, or externs.
const WGSL_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_128bit: false, allow_64bit: false,
    allow_decimal: false,
    allow_string: false,
    allow_bytes: false,
    allow_choice_payload: false,
    allow_match: false,
    allow_recursion: false,
    allow_impure: false,
    allow_hash: false,
    allow_slice_scalar: false,
    allow_slice_agg: false,
    allow_own: false,
    allow_containers: false,
    allow_externs: false,
};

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

/// `fn name(params) -> ret { body }`, preceded by any wrapper it registered first.
// @sace-calls wgsl_type_of
// @sace-calls wgsl_local_name
// @sace-calls wgsl_fn_ident
// @sace-calls wgsl_start_function
// @sace-calls wgsl_emit_stmt
// @sace-calls wgsl_body_without_final_unit_return
// @sace-calls emit_pending
// @sace-calls wgsl_fault_poll_text
fn wgsl_emit_function(out: &mut String, mir: &MirModule, func: &MirFunction, state: &mut WgslModule) -> Result<(), EmitError> {
    let ret = if func.ret == MirType::Unit { String::new() } else { format!(" -> {}", wgsl_type_of(&func.ret)?) };
    let mut params = Vec::with_capacity(func.params.len());
    for p in &func.params {
        let ty = wgsl_type_of(&p.ty)?;
        let name = wgsl_local_name(&p.name).ok_or_else(|| unsupported(TARGET, format!("parameter `{}`", p.name)))?;
        params.push(if p.mode == ParamMode::Edit { format!("{name}: ptr<function, {ty}>") } else { format!("{name}: {ty}") });
    }
    let mut code = format!("fn {}({}){ret} {{\n", wgsl_fn_ident(&func.name), params.join(", "));
    let may_fault = {
        let mut f = wgsl_start_function(mir, func, state);
        for stmt in wgsl_body_without_final_unit_return(func) {
            wgsl_emit_stmt(&mut code, stmt, 4, &mut f)?;
        }
        f.may_fault
    };
    // Loop heads poll `sal_fault` only in a function that can fault, so a fault never spins a
    // loop whose operands the faulting check zeroed.
    let poll = if may_fault { Some(wgsl_fault_poll_text(&func.ret)?) } else { None };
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

/// Unit aliases, structs (each after the structs it holds by value), then functions callee-first
/// (both in lexical Kahn order, so declaration order never changes the output).
// @sace-calls wgsl_ident
// @sace-calls wgsl_type_of
// @sace-calls wgsl_record_order
// @sace-calls wgsl_fn_ident
// @sace-calls wgsl_occupied_names
// @sace-calls with_reserved
// @sace-calls wgsl_emit_function
// @sace-calls emit_wgsl_helpers
fn emit_wgsl_module(mir: &MirModule, order: &[&MirFunction]) -> Result<String, EmitError> {
    let mut body = String::new();
    for (name, base) in &mir.units {
        let _ = writeln!(body, "alias {} = {};\n", wgsl_ident(name), wgsl_type_of(base)?);
    }
    for record in wgsl_record_order(mir)? {
        let _ = writeln!(body, "struct {} {{", wgsl_fn_ident(&record.name));
        for field in &record.fields {
            let _ = writeln!(body, "    {}: {},", wgsl_ident(&field.name), wgsl_type_of(&field.ty)?);
        }
        body.push_str("}\n\n");
    }
    let wrappers = WgslWrappers::with_reserved(wgsl_occupied_names(mir));
    let mut state = WgslModule { helpers: BTreeSet::new(), wrappers, fault: false, faulting: BTreeSet::new() };
    for func in order {
        wgsl_emit_function(&mut body, mir, func, &mut state)?;
    }
    let mut out = String::from("// Generated by SAL Stage 0 — WebGPU Shading Language (WGSL) GPU compute subset\n\n");
    emit_wgsl_helpers(&mut out, &state.helpers, state.fault)?;
    out.push_str(&body);
    Ok(out)
}

/// Emit `module` as a WGSL compute library from its `SAL-MIR`.
///
/// # Errors
/// [`EmitError::Unsupported`] for any construct outside the WGSL GPU subset.
// @sace-calls wgsl_pipeline
// @sace-calls gate
pub fn emit_wgsl_from_module(module: &Module) -> Result<String, EmitError> {
    wgsl_pipeline(module).map_err(|e| {
        // Heap-runtime constructs (`Own<T>`, typed containers) and views keep the shared
        // diagnostic, even when monomorphized `Option<Own<T>>` choices fail closed first.
        let items: Vec<&Item> = module.items.iter().collect();
        match super::p112::gate(&items, TARGET) {
            Err(heap) => heap,
            Ok(()) => e,
        }
    })
}

/// Zero-length arrays, aliased call arguments, `SAL-MIR` lowering, literal narrowing, the WGSL
/// pre-checks, callee-first order, [`gate_mir`], then printing.
// @sace-calls wgsl_reject_zero_arrays
// @sace-calls wgsl_reject_aliased_calls
// @sace-calls lower_for_emit
// @sace-calls wgsl_narrow_literals
// @sace-calls wgsl_precheck
// @sace-calls wgsl_function_order
// @sace-calls gate_mir
// @sace-calls emit_wgsl_module
fn wgsl_pipeline(module: &Module) -> Result<String, EmitError> {
    wgsl_reject_zero_arrays(module)?;
    wgsl_reject_aliased_calls(module)?;
    let mut mir = lower_for_emit(module, TARGET)?;
    wgsl_narrow_literals(&mut mir);
    wgsl_precheck(&mir)?;
    let order = wgsl_function_order(&mir)?;
    gate_mir(&mir, TARGET, &WGSL_FEATURES)?;
    emit_wgsl_module(&mir, &order)
}

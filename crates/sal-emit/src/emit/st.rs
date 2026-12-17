//! IEC 61131-3 Structured Text (PLC) emitter over `SAL-MIR`: a fail-closed AST pre-gate (heap
//! runtime / views, `try`, aliased `edit` arguments, payload choices), then [`lower_for_emit`] +
//! [`gate_mir`], then `TYPE`s and `FUNCTION`s in lexical dependency order. Every `FUNCTION`
//! threads `SAL_FAULT` / `SAL_FAULT_CODE` (`VAR_IN_OUT`) and returns as soon as it is raised.
//! Under `--proofs`, `st_proofs` drops the checks of certified sites.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

#[path = "st_checked.rs"]
mod st_checked;

#[path = "st_expr.rs"]
mod st_expr;

#[path = "st_frame.rs"]
mod st_frame;

#[path = "st_p111.rs"]
mod st_p111;

#[path = "st_stmt.rs"]
mod st_stmt;

#[path = "st_proofs.rs"]
mod st_proofs;

pub use st_proofs::emit_st_with_proofs;

use super::common::check_module_ast_aliasing;
use super::mir_common::{HEAP_WHY, MirTargetFeatures, gate_mir, lower_for_emit, mir_ident_mangle, topo_fn_order, topo_type_order};
use sal_core::targets::TargetId;
use super::p111_walk::Node;
use super::p112::walk_fn;
use super::{EmitError, unsupported};
use sal_mir::elide::ProvedNodes;
use sal_mir::mir::{MirFunction, MirModule, MirType};
use sal_core::ast::{Expr, Item, Module, TypeExpr};
use st_checked::{
    ST_FAULT_GUARD, StGlobals, StModuleTracker, TARGET, emit_st_checked_helpers,
    st_register_unique, st_reserved, st_return_type, st_sanitize, st_type,
};
use st_expr::StFn;
use st_frame::{StFrame, st_field};
use std::cell::Cell;

/// Source-level checks `SAL-MIR` cannot see (or names less crisply): `try (?)` and AST-level
/// MVS-aliased call arguments.
// @sace-calls check_module_ast_aliasing
// @sace-calls st_ast_type_gate
// @sace-calls walk_fn
fn st_ast_gate(module: &Module) -> Result<(), EmitError> {
    check_module_ast_aliasing(module, TARGET)?;
    let mut found = Ok(());
    for item in &module.items {
        if let Item::Fn(f) = item {
            for ty in f.sig.params.iter().map(|p| &p.ty).chain([&f.sig.ret]) {
                st_ast_type_gate(ty)?;
            }
            walk_fn(f, &mut |node| {
                if let (Ok(()), Node::Expr(Expr::Try { .. })) = (&found, node) {
                    found = Err(unsupported(TARGET, "try (?)"));
                }
            });
        }
    }
    found
}

/// Registers a module-scope ST name (`TYPE`, enumerator, or `FUNCTION`) in the one shared,
/// case-insensitive `seen` set, rejecting the emitter's reserved names: IEC identifiers are
/// case-insensitive and these share one scope (MatIEC fails on a `TYPE` / `FUNCTION`, an
/// enumerator / `FUNCTION`, or a cross-choice enumerator collision). A `TYPE` / `FUNCTION` (a
/// POU, resolved through `StGlobals`) named like a MatIEC standard-library identifier is escaped
/// first (`st_global_ident`); enumerators keep their spelling, which every use site repeats.
// @sace-calls st_register_unique
// @sace-calls st_reserved
fn st_register_global(seen: &mut BTreeSet<String>, raw: &str, kind: &str) -> Result<String, EmitError> {
    let escaped = if kind == "variant" { raw.to_string() } else { st_checked::st_global_ident(raw) };
    let name = st_register_unique(seen, &escaped, kind)?;
    if st_reserved(&name) {
        return Err(unsupported(TARGET, format!("{kind} `{raw}` collides with an emitter-reserved ST name")));
    }
    Ok(name)
}

/// `TYPE` declarations (each after the types it holds by value, named `ARRAY` types just before
/// their first user); returns the type names. A variant name several choices share (`Open` in
/// `Valve` and `Breaker`) becomes `<Type>_<Variant>` in each, since enumerators share one scope.
// @sace-calls topo_type_order
// @sace-calls st_register_global
// @sace-calls st_sanitize
// @sace-calls mir_ident_mangle
// @sace-calls st_type
// @sace-calls st_field
// @sace-calls take_array_decls
fn emit_types(mir: &MirModule, out: &mut String, seen: &mut BTreeSet<String>) -> Result<StGlobals, EmitError> {
    let base = |v: &str| v.rsplit("::").next().unwrap_or(v).to_string();
    let mut shared: BTreeMap<String, usize> = BTreeMap::new();
    for c in mir.choices.values() {
        c.variants.iter().for_each(|v| *shared.entry(base(&v.name).to_ascii_uppercase()).or_default() += 1);
    }
    let order: Vec<&str> = topo_type_order(mir, TARGET)?.into_iter().map(|(n, _)| n).collect();
    let mut g = StGlobals { types: BTreeMap::new(), fns: BTreeMap::new(), variants: BTreeMap::new(), taken: BTreeSet::new(), arrays: Cell::default() };
    for name in order {
        let st_name = st_register_global(seen, &st_sanitize(&mir_ident_mangle(name)), "type")?;
        g.types.insert(name.to_string(), st_name.clone());
        if let Some(c) = mir.choices.get(name) {
            let (mut tags, mut names) = (BTreeMap::new(), Vec::new());
            for v in &c.variants {
                let b = base(&v.name);
                let raw = if shared.get(&b.to_ascii_uppercase()).is_some_and(|n| *n > 1) { format!("{st_name}_{b}") } else { b };
                let st = st_register_global(seen, &raw, "variant")?;
                tags.insert(v.tag, st.clone());
                names.push(st);
            }
            g.variants.insert(name.to_string(), tags);
            let _ = writeln!(out, "TYPE {st_name} : ({});\nEND_TYPE\n", names.join(", "));
        } else if let Some(r) = mir.records.get(name) {
            let (mut seen_fields, mut body) = (BTreeSet::new(), String::new());
            for f in &r.fields {
                let (ty, field) = (st_type(&f.ty, &g)?, st_field(&f.name));
                if !seen_fields.insert(field.to_ascii_uppercase()) {
                    return Err(unsupported(TARGET, format!("case-insensitive ST identifier collision on field `{}`", f.name)));
                }
                let _ = writeln!(body, "    {field} : {ty};");
            }
            out.push_str(&g.take_array_decls());
            let _ = writeln!(out, "TYPE {st_name} :\nSTRUCT\n{body}END_STRUCT;\nEND_TYPE\n");
        }
    }
    mir.units.values().try_for_each(|ty| st_type(ty, &g).map(|_| ()))?;
    Ok(g)
}

/// One `FUNCTION`: `VAR_INPUT` (by value), `VAR_IN_OUT` (`edit` + the fault pair), `VAR`
/// (locals + temps), the entry fault guard, then the body.
// @sace-calls frame
// @sace-calls block
// @sace-calls fn_name
// @sace-calls st_return_type
fn emit_fn(out: &mut String, f: &MirFunction, mir: &MirModule, g: &StGlobals, trk: &mut StModuleTracker, proved: &ProvedNodes) -> Result<(), EmitError> {
    let fn_var = g.fn_name(&f.name)?.to_string();
    let ret = st_return_type(&f.ret, g)?;
    let StFrame { names, inputs, mut inouts, locals } = StFrame::frame(f, &fn_var, g)?;
    let mut st = StFn { mir, globals: g, trk, names, temps: Vec::new(), fn_var, unit_ret: f.ret == MirType::Unit, proved, elided: 0 };
    let mut body = format!("    {ST_FAULT_GUARD}\n");
    st.block(&mut body, 4, &f.body)?;
    inouts.extend([("SAL_FAULT".to_string(), "BOOL".to_string()), ("SAL_FAULT_CODE".to_string(), "DINT".to_string())]);
    let _ = writeln!(out, "FUNCTION {} : {ret}", st.fn_var);
    let temps = st.temps.iter().enumerate().map(|(i, ty)| (format!("SAL_TEMP_{i}"), ty.clone()));
    let vars: Vec<(String, String)> = locals.into_iter().chain(temps).collect();
    for (kw, decls) in [("VAR_INPUT", &inputs), ("VAR_IN_OUT", &inouts), ("VAR", &vars)] {
        if !decls.is_empty() {
            let _ = writeln!(out, "{kw}");
            for (name, ty) in decls {
                let _ = writeln!(out, "    {name} : {ty};");
            }
            out.push_str("END_VAR\n");
        }
    }
    out.push_str(&body);
    out.push_str("END_FUNCTION\n\n");
    Ok(())
}

/// Emit `module` as IEC 61131-3 Structured Text (`emit::emit_module` dispatches here).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct Structured Text cannot soundly lower.
// @sace-calls st_ast_gate
// @sace-calls lower_for_emit
// @sace-calls emit_st_mir
pub fn emit_st_from_module(module: &Module) -> Result<String, EmitError> {
    st_ast_gate(module)?;
    let mir = lower_for_emit(module, TARGET)?;
    emit_st_mir(&mir, &ProvedNodes::new())
}

/// The ST source of the executable `mir`, emitting the checks of the certified `proved` nodes
/// (`st_proofs`) as plain ST; with no `proved` node, every check is emitted.
// @sace-calls gate_mir
// @sace-calls emit_types
// @sace-calls topo_fn_order
// @sace-calls emit_fn
// @sace-calls emit_st_checked_helpers
// @sace-calls st_register_global
// @sace-calls st_sanitize
// @sace-calls mir_ident_mangle
// @sace-calls take_array_decls
fn emit_st_mir(mir: &MirModule, proved: &ProvedNodes) -> Result<String, EmitError> {
    gate_mir(mir, TARGET, &MirTargetFeatures::from_target(TargetId::St))?;
    let (mut types, mut seen) = (String::new(), BTreeSet::new());
    let mut g = emit_types(mir, &mut types, &mut seen)?;
    let order = topo_fn_order(mir, TARGET)?;
    for f in &order {
        let st_name = st_register_global(&mut seen, &st_sanitize(&mir_ident_mangle(&f.name)), "function")?;
        g.fns.insert(f.name.clone(), st_name);
    }
    g.taken = seen;
    let mut trk = StModuleTracker { helpers: BTreeSet::new(), p111: BTreeSet::new() };
    let mut fns = String::new();
    for f in order {
        emit_fn(&mut fns, f, mir, &g, &mut trk, proved)?;
    }
    let mut out = String::from("(* Generated by SAL Stage 0 — IEC 61131-3 Structured Text for PLCs *)

");
    out.push_str(&types);
    out.push_str(&g.take_array_decls());
    emit_st_checked_helpers(&mut out, &trk.helpers);
    trk.p111.iter().for_each(|helper| out.push_str(helper));
    out.push_str(&fns);
    Ok(out)
}

fn st_ast_type_gate(ty: &TypeExpr) -> Result<(), EmitError> {
    match ty {
        TypeExpr::Named(n) if n == "StrSlice" => Err(unsupported(TARGET, format!("`{n}`: {HEAP_WHY}"))),
        TypeExpr::Generic { name, .. } if name == "Slice" => {
            Err(unsupported(TARGET, format!("`{ty}`: borrowed Slice views")))
        }
        TypeExpr::Generic { name, .. }
            if matches!(name.as_str(), "Own" | "Pool" | "Id" | "List" | "Map" | "Set") =>
        {
            Err(unsupported(TARGET, format!("`{ty}`: {HEAP_WHY}")))
        }
        TypeExpr::Generic { args, .. } => args.iter().try_for_each(st_ast_type_gate),
        TypeExpr::Array { elem, .. } => st_ast_type_gate(elem),
        TypeExpr::Fn { params, ret, .. } => {
            params.iter().try_for_each(|p| st_ast_type_gate(&p.ty))?;
            st_ast_type_gate(ret)
        }
        TypeExpr::Named(_) => Ok(()),
    }
}

#[path = "st_float.rs"]
mod st_float;

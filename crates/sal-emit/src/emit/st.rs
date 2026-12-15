//! IEC 61131-3 Structured Text (PLC) emitter over `SAL-MIR`: a fail-closed AST pre-gate (heap
//! runtime / views, `try`, aliased `edit` arguments, payload choices), then [`lower_for_emit`] +
//! [`gate_mir`], then `TYPE`s and `FUNCTION`s in lexical dependency order. Every `FUNCTION`
//! threads `SAL_FAULT` / `SAL_FAULT_CODE` (`VAR_IN_OUT`) and returns as soon as it is raised.

#![forbid(unsafe_code)]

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

use super::mir_common::{MirTargetFeatures, gate_mir, lower_for_emit, mir_ident_mangle, mir_uses_decimal};
use super::p111_walk::Node;
use super::p112::{gate, walk_fn};
use super::{EmitError, check_call_aliasing, check_choice_no_payload, unsupported};
use sal_mir::mir::{MirFunction, MirModule, MirType};
use sal_core::ast::{Expr, Item, Module};
use st_checked::{
    ST_FAULT_GUARD, StGlobals, StModuleTracker, TARGET, emit_st_checked_helpers,
    st_register_unique, st_reserved, st_return_type, st_sanitize, st_type,
};
use st_expr::StFn;
use st_frame::{StFrame, fn_callees, st_field};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Structured Text lowers 64-bit scalars, tag-only `match`, and effectful functions; no
/// `Decimal`, `String`, `Bytes`, payload choices, recursion, `hash`, views, `Own`,
/// containers, or externs.
const ST_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_128bit: false, allow_64bit: true, allow_decimal: false, allow_string: false, allow_bytes: false,
    allow_choice_payload: false, allow_match: true, allow_recursion: false, allow_impure: true,
    allow_hash: false, allow_slice_scalar: false, allow_slice_agg: false, allow_own: false,
    allow_containers: false, allow_externs: false,
};

/// Source-level checks `SAL-MIR` cannot see (or names less crisply): heap-runtime types and
/// views ([`gate`]), payload choices, `try`, and MVS-aliased call arguments.
// @sace-calls gate
// @sace-calls walk_fn
// @sace-calls check_choice_no_payload
// @sace-calls check_call_aliasing
fn st_ast_gate(module: &Module) -> Result<(), EmitError> {
    let items: Vec<&Item> = module.items.iter().collect();
    gate(&items, TARGET)?;
    let mut found = Ok(());
    for item in &module.items {
        match item {
            Item::Choice(c) => check_choice_no_payload(c, TARGET)?,
            Item::Fn(f) => walk_fn(f, &mut |node| {
                if found.is_ok() {
                    found = match node {
                        Node::Expr(Expr::Try { .. }) => Err(unsupported(TARGET, "try (?)")),
                        Node::Expr(Expr::Call { args, .. }) => check_call_aliasing(args, TARGET),
                        _ => Ok(()),
                    };
                }
            }),
            _ => {}
        }
    }
    found
}

/// Kahn's algorithm, picking the lexically first ready node (`deps` outside `graph` ignored);
/// `None` on a cycle.
fn kahn_order<'a>(graph: &BTreeMap<&'a str, BTreeSet<&'a str>>) -> Option<Vec<&'a str>> {
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut pending = BTreeMap::new();
    for (&name, deps) in graph {
        let deps: Vec<&str> = deps.iter().copied().filter(|d| graph.contains_key(d) && *d != name).collect();
        deps.iter().for_each(|&d| users.entry(d).or_default().push(name));
        pending.insert(name, deps.len());
    }
    let mut ready: BTreeSet<&str> = pending.iter().filter(|(_, n)| **n == 0).map(|(&k, _)| k).collect();
    let mut order = Vec::with_capacity(graph.len());
    while let Some(name) = ready.pop_first() {
        order.push(name);
        for user in users.remove(name).into_iter().flatten() {
            if let Some(n) = pending.get_mut(user) {
                *n -= 1;
                if *n == 0 {
                    ready.insert(user);
                }
            }
        }
    }
    (order.len() == graph.len()).then_some(order)
}

/// The records / choices `ty` holds by value.
fn value_deps<'a>(ty: &'a MirType, out: &mut BTreeSet<&'a str>) {
    match ty {
        MirType::Record(n) | MirType::Choice(n) => {
            out.insert(n.as_str());
        }
        MirType::Array(elem, _) => value_deps(elem, out),
        _ => {}
    }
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
// @sace-calls kahn_order
// @sace-calls value_deps
// @sace-calls st_register_global
// @sace-calls st_sanitize
// @sace-calls mir_ident_mangle
// @sace-calls st_type
// @sace-calls st_field
// @sace-calls take_array_decls
fn emit_types(mir: &MirModule, out: &mut String, seen: &mut BTreeSet<String>) -> Result<StGlobals, EmitError> {
    let mut graph: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for r in mir.records.values() {
        let deps = graph.entry(r.name.as_str()).or_default();
        r.fields.iter().for_each(|f| value_deps(&f.ty, deps));
    }
    let base = |v: &str| v.rsplit("::").next().unwrap_or(v).to_string();
    let mut shared: BTreeMap<String, usize> = BTreeMap::new();
    for c in mir.choices.values() {
        graph.entry(c.name.as_str()).or_default();
        c.variants.iter().for_each(|v| *shared.entry(base(&v.name).to_ascii_uppercase()).or_default() += 1);
    }
    let order = kahn_order(&graph).ok_or_else(|| unsupported(TARGET, "cyclic type"))?;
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
fn emit_fn(out: &mut String, f: &MirFunction, mir: &MirModule, g: &StGlobals, trk: &mut StModuleTracker) -> Result<(), EmitError> {
    let fn_var = g.fn_name(&f.name)?.to_string();
    let ret = st_return_type(&f.ret, g)?;
    let StFrame { names, inputs, mut inouts, locals } = StFrame::frame(f, &fn_var, g)?;
    let mut st = StFn { mir, globals: g, trk, names, temps: Vec::new(), fn_var, unit_ret: f.ret == MirType::Unit };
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
// @sace-calls mir_uses_decimal
// @sace-calls gate_mir
// @sace-calls emit_types
// @sace-calls fn_callees
// @sace-calls kahn_order
// @sace-calls emit_fn
// @sace-calls emit_st_checked_helpers
// @sace-calls st_register_global
// @sace-calls st_sanitize
// @sace-calls mir_ident_mangle
// @sace-calls contains_decimal
// @sace-calls take_array_decls
pub fn emit_st_from_module(module: &Module) -> Result<String, EmitError> {
    st_ast_gate(module)?;
    let mir = lower_for_emit(module, TARGET)?;
    if mir_uses_decimal(&mir) || mir.units.values().any(|t| mir.contains_decimal(t)) {
        return Err(unsupported(TARGET, "Decimal"));
    }
    gate_mir(&mir, TARGET, &ST_FEATURES)?;
    let (mut types, mut seen) = (String::new(), BTreeSet::new());
    let mut g = emit_types(&mir, &mut types, &mut seen)?;
    let graph: BTreeMap<&str, BTreeSet<&str>> = mir.functions.iter().map(|f| (f.name.as_str(), fn_callees(f))).collect();
    let order = kahn_order(&graph).ok_or_else(|| unsupported(TARGET, "recursive call"))?;
    for &name in &order {
        let st_name = st_register_global(&mut seen, &st_sanitize(&mir_ident_mangle(name)), "function")?;
        g.fns.insert(name.to_string(), st_name);
    }
    g.taken = seen;
    let mut trk = StModuleTracker { helpers: BTreeSet::new(), p111: BTreeSet::new() };
    let mut fns = String::new();
    for name in order {
        if let Some(f) = mir.functions.iter().find(|f| f.name == name) {
            emit_fn(&mut fns, f, &mir, &g, &mut trk)?;
        }
    }
    let mut out = String::from("(* Generated by SAL Stage 0 — IEC 61131-3 Structured Text for PLCs *)\n\n");
    out.push_str(&types);
    out.push_str(&g.take_array_decls());
    emit_st_checked_helpers(&mut out, &trk.helpers);
    trk.p111.iter().for_each(|helper| out.push_str(helper));
    out.push_str(&fns);
    Ok(out)
}

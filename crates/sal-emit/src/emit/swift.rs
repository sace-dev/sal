//! Swift 6 source emitter over `SAL-MIR`: [`lower_for_emit`] + [`gate_mir`], then a direct
//! printer for declarations (`typealias` units, `struct` records, `enum` choices, `@_silgen_name`
//! externs) and functions (`swift_stmt` / `swift_expr` / `swift_ops`), with the prelude of
//! `swift_rt`, and the shared view / structural-hash helpers the module uses.

#![forbid(unsafe_code)]

#[path = "swift_expr.rs"]
mod swift_expr;

#[path = "swift_ops.rs"]
mod swift_ops;

#[path = "swift_rt.rs"]
mod swift_rt;

#[path = "swift_stmt.rs"]
mod swift_stmt;

#[path = "swift_view.rs"]
mod swift_view;

use super::common::unsupported;
use super::mir_common::{
    MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, mir_ident_mangle, mir_uses_decimal, mir_uses_views, topo_type_order,
};
use super::{EmitError, p112, p112_views};
use sal_mir::mir::{MirChoice, MirExpr, MirExprKind, MirExtern, MirFunction, MirModule, MirParam, MirRecord, MirType, extern_symbol};
use sal_core::ast::{Module, ParamMode};
use std::fmt::Write as _;
use swift_ops::int_name;
use swift_rt::swift_ident;

const TARGET: &str = "swift";

/// What Swift 6 lowers natively: `Bytes` values are `[UInt8]` (no runtime builtin can build or
/// mutate one, so only declarations and pass-through use them); runtime containers, handles and
/// every runtime builtin but the UTF-8 text and `Decimal` ones fail closed ([`swift_runtime_gate`],
/// [`heap_gate`], then [`gate_mir`]).
const SWIFT_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_128bit: false, allow_64bit: true, allow_decimal: true, allow_string: true, allow_bytes: true,
    allow_choice_payload: true, allow_match: true, allow_recursion: true, allow_impure: true,
    allow_hash: true, allow_slice_scalar: true, allow_slice_agg: true, allow_own: false,
    allow_containers: false, allow_externs: true,
};

/// Structural-hash externs, printed as native helpers by [`p112::attach_hash_helpers`].
const HASH_EXTERNS: [&str; 3] = ["sal_rt_hash_init", "sal_rt_hash_mix", "sal_rt_dec_hash"];

/// Why a view over an rvalue array fails closed (`SAL-MIR` verification rejects it too).
const TEMP_VIEW: &str = "`asSlice` over a temporary array (bind it with `let` and borrow the variable)";

const HEAP_WHY: &str = "Own boxes, typed containers and StrSlice views need the SAL heap runtime, which source emitters do not link yet";

/// Fail-closed error for a construct backed by the SAL heap runtime.
// @sace-calls unsupported
fn heap_error(what: &str) -> EmitError {
    unsupported(TARGET, format!("{what}: {HEAP_WHY}"))
}

/// `true` if `ty` holds an `Own` box, a container, a runtime handle or a `StrSlice` view.
fn needs_heap(ty: &MirType) -> bool {
    match ty {
        MirType::Array(elem, _) | MirType::Slice(elem) => needs_heap(elem),
        other => matches!(other, MirType::Own(_) | MirType::Container(..) | MirType::Handle | MirType::StrSlice),
    }
}

/// Rejects heap-runtime types in every unit, field, extern and function signature (body types
/// fail closed while printing).
// @sace-calls needs_heap
// @sace-calls heap_error
fn heap_gate(mir: &MirModule) -> Result<(), EmitError> {
    let fields = mir.records.values().flat_map(|r| &r.fields).chain(mir.choices.values().flat_map(|c| &c.variants).flat_map(|v| &v.fields));
    let sigs = mir.functions.iter().flat_map(|f| f.params.iter().map(|p| &p.ty).chain([&f.ret]));
    let externs = mir.externs.iter().flat_map(|e| e.params.iter().map(|p| &p.ty).chain([&e.ret]));
    let mut all = mir.units.values().chain(fields.map(|f| &f.ty)).chain(sigs).chain(externs);
    all.find(|ty| needs_heap(ty)).map_or(Ok(()), |ty| Err(heap_error(&format!("`{ty:?}`"))))
}

/// Names the first runtime builtin Swift does not print natively by its SAL name (`listNew`),
/// before [`gate_mir`] could only report the container type it returns.
// @sace-calls visit_block
// @sace-calls swift_runtime_error
fn swift_runtime_gate(mir: &MirModule) -> Result<(), EmitError> {
    for f in &mir.functions {
        let mut found: Option<&str> = None;
        swift_stmt::visit_block(&f.body, &mut |node| {
            if let swift_stmt::Visit::Expr(MirExpr { kind: MirExprKind::Runtime { symbol, .. }, .. }) = node
                && found.is_none()
                && !swift_expr::SWIFT_RUNTIME.contains(&symbol.as_str())
            {
                found = Some(symbol.as_str());
            }
        });
        if let Some(symbol) = found {
            return Err(swift_expr::swift_runtime_error(symbol));
        }
    }
    Ok(())
}

/// Swift spelling of a (possibly qualified) record / choice / variant / function name.
// @sace-calls mir_ident_mangle
// @sace-calls swift_ident
fn type_ident(name: &str) -> String {
    swift_ident(&mir_ident_mangle(name))
}

/// The Swift type of `ty` (`unit` aliases are already resolved in `SAL-MIR`).
// @sace-calls int_name
// @sace-calls type_ident
// @sace-calls heap_error
fn swift_ty(ty: &MirType) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) => int_name(*w).to_string(),
        MirType::Float32 => "Float".to_string(),
        MirType::Float64 => "Double".to_string(),
        MirType::Decimal => "Decimal".to_string(),
        MirType::Bool => "Bool".to_string(),
        MirType::String => "String".to_string(),
        MirType::Unit => "Void".to_string(),
        MirType::Record(n) | MirType::Choice(n) => type_ident(n),
        MirType::Array(_, 0) => return Err(unsupported(TARGET, "zero-length Array")),
        MirType::Array(elem, _) => format!("[{}]", swift_ty(elem)?),
        MirType::Slice(elem) => format!("ArraySlice<{}>", swift_ty(elem)?),
        MirType::Bytes => "[UInt8]".to_string(),
        other => return Err(heap_error(&format!("`{other:?}`"))),
    })
}

/// `_ name: T` / `_ name: inout T` (`edit`).
// @sace-calls swift_ty
fn param_sig(name: &str, p: &MirParam) -> Result<String, EmitError> {
    let inout = if p.mode == ParamMode::Edit { "inout " } else { "" };
    Ok(format!("_ {name}: {inout}{}", swift_ty(&p.ty)?))
}

/// The field-wise `SalEq` conformance of a generated `struct` / `enum`.
fn sal_eq_conformance(out: &mut String, ty: &str, body: &str) {
    let _ = write!(out, "extension {ty}: SalEq {{\n    func salEq(_ other: {ty}) -> Bool {{\n{body}    }}\n}}\n\n");
}

/// `public struct` with a memberwise `init` in field order, then its `SalEq` conformance.
// @sace-calls type_ident
// @sace-calls swift_ty
// @sace-calls swift_ident
// @sace-calls sal_eq_conformance
fn emit_record(out: &mut String, r: &MirRecord) -> Result<(), EmitError> {
    let ty = type_ident(&r.name);
    let _ = writeln!(out, "public struct {ty}: Sendable, Equatable {{");
    let mut init = Vec::with_capacity(r.fields.len());
    for (idx, f) in r.fields.iter().enumerate() {
        let (name, fty) = (swift_ident(&f.name), swift_ty(&f.ty)?);
        let _ = writeln!(out, "    public var {name}: {fty}");
        init.push(format!("{name} __sal_p{idx}: {fty}"));
    }
    let _ = writeln!(out, "    public init({}) {{", init.join(", "));
    for (idx, f) in r.fields.iter().enumerate() {
        let _ = writeln!(out, "        self.{} = __sal_p{idx}", swift_ident(&f.name));
    }
    out.push_str("    }\n}\n\n");
    let eqs: Vec<String> = r.fields.iter().map(|f| swift_ident(&f.name)).map(|f| format!("self.{f}.salEq(other.{f})")).collect();
    let all = if eqs.is_empty() { "true".to_string() } else { eqs.join(" && ") };
    sal_eq_conformance(out, &ty, &format!("        return {all}\n"));
    Ok(())
}

/// `public enum` (labelled payloads in declaration order), then its `SalEq` conformance.
// @sace-calls type_ident
// @sace-calls swift_ty
// @sace-calls swift_ident
// @sace-calls sal_eq_conformance
fn emit_choice(out: &mut String, c: &MirChoice) -> Result<(), EmitError> {
    let ty = type_ident(&c.name);
    let _ = writeln!(out, "public enum {ty}: Sendable, Equatable {{");
    let mut arms = String::from("        switch (self, other) {\n");
    for v in &c.variants {
        let vname = type_ident(&v.name);
        if v.fields.is_empty() {
            let _ = writeln!(out, "    case {vname}");
            let _ = writeln!(arms, "        case (.{vname}, .{vname}): return true");
            continue;
        }
        let fs: Result<Vec<String>, EmitError> = v.fields.iter().map(|f| Ok(format!("{}: {}", swift_ident(&f.name), swift_ty(&f.ty)?))).collect();
        let _ = writeln!(out, "    case {vname}({})", fs?.join(", "));
        let side = |p: &str| (0..v.fields.len()).map(|k| format!("{p}{k}")).collect::<Vec<_>>().join(", ");
        let eqs: Vec<String> = (0..v.fields.len()).map(|k| format!("l{k}.salEq(r{k})")).collect();
        let _ = writeln!(arms, "        case let (.{vname}({}), .{vname}({})): return {}", side("l"), side("r"), eqs.join(" && "));
    }
    out.push_str("}\n\n");
    if c.variants.len() > 1 {
        arms.push_str("        default: return false\n");
    }
    sal_eq_conformance(out, &ty, &(arms + "        }\n"));
    Ok(())
}

/// A host function declared by its native symbol (`ffi::puts` links as `puts`).
// @sace-calls extern_symbol
// @sace-calls type_ident
// @sace-calls param_sig
// @sace-calls swift_ident
// @sace-calls swift_ty
fn emit_extern(out: &mut String, e: &MirExtern) -> Result<(), EmitError> {
    let params: Result<Vec<String>, EmitError> = e.params.iter().map(|p| param_sig(&swift_ident(&p.name), p)).collect();
    let (symbol, name) = (extern_symbol(&e.name), type_ident(&e.name));
    let _ = writeln!(out, "@_silgen_name(\"{symbol}\")\npublic func {name}({}) -> {}\n", params?.join(", "), swift_ty(&e.ret)?);
    Ok(())
}

/// Names a view over an rvalue array the way every source emitter does.
fn name_temp_view(e: EmitError) -> EmitError {
    let EmitError::Unsupported { target, construct } = e;
    let named = construct.contains("`asSlice` of an array must borrow");
    EmitError::Unsupported { target, construct: if named { format!("{TEMP_VIEW}: {construct}") } else { construct } }
}

/// Emit `module` as Swift 6 source (`emit::emit_module` dispatches here).
///
/// # Errors
/// [`EmitError::Unsupported`] when the module uses a construct Swift cannot soundly lower.
// @sace-calls lower_for_emit
// @sace-calls name_temp_view
// @sace-calls heap_gate
// @sace-calls swift_runtime_gate
// @sace-calls gate_mir
// @sace-calls mir_uses_decimal
// @sace-calls push_prelude
// @sace-calls emit_declarations
// @sace-calls emit_fn
// @sace-calls attach_view_helpers
// @sace-calls mir_uses_views
// @sace-calls attach_hash_helpers
// @sace-calls mir_hash_use
// @sace-calls check_escaping_temp_views
pub fn emit_swift_from_module(module: &Module) -> Result<String, EmitError> {
    for item in &module.items {
        if let sal_core::ast::Item::Fn(f) = item {
            p112_views::check_escaping_temp_views(TARGET, &f.body)?;
        }
    }
    let mir = lower_for_emit(module, TARGET).map_err(name_temp_view)?;
    heap_gate(&mir)?;
    swift_runtime_gate(&mir)?;
    gate_mir(&mir, TARGET, &SWIFT_FEATURES)?;
    let mut out = String::new();
    let has_types = !(mir.records.is_empty() && mir.choices.is_empty());
    swift_rt::push_prelude(&mut out, !mir.functions.is_empty(), has_types, mir_uses_decimal(&mir));
    emit_declarations(&mut out, &mir)?;
    let mut fns: Vec<&MirFunction> = mir.functions.iter().collect();
    fns.sort_by(|a, b| a.name.cmp(&b.name));
    for f in fns {
        swift_stmt::emit_fn(&mut out, &mir, f)?;
    }
    let out = p112_views::attach_view_helpers(TARGET, out, mir_uses_views(&mir));
    Ok(p112::attach_hash_helpers(TARGET, out, mir_hash_use(&mir)))
}

/// Units, then records / choices (each after the types it holds by value), then the externs
/// other than the structural-hash ones, in name order.
// @sace-calls type_ident
// @sace-calls swift_ty
// @sace-calls topo_type_order
// @sace-calls emit_choice
// @sace-calls emit_record
// @sace-calls emit_extern
fn emit_declarations(out: &mut String, mir: &MirModule) -> Result<(), EmitError> {
    for (name, ty) in &mir.units {
        let _ = writeln!(out, "public typealias {} = {}\n", type_ident(name), swift_ty(ty)?);
    }
    for (name, is_choice) in topo_type_order(mir) {
        match (is_choice, mir.choices.get(name), mir.records.get(name)) {
            (true, Some(c), _) => emit_choice(out, c)?,
            (false, _, Some(r)) => emit_record(out, r)?,
            _ => {}
        }
    }
    let mut externs: Vec<&MirExtern> = mir.externs.iter().filter(|e| !HASH_EXTERNS.contains(&e.name.as_str())).collect();
    externs.sort_by(|a, b| a.name.cmp(&b.name));
    externs.into_iter().try_for_each(|e| emit_extern(out, e))
}

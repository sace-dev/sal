//! Kotlin/JVM 21 source emitter over `SAL-MIR`: the checked module is lowered once by
//! [`lower_for_emit`], screened by the Kotlin pre-gate (`kotlin_check`) and [`gate_mir`], then
//! printed straight from the [`MirModule`]. Records are `data class`es with deep-copying value
//! semantics, choices are `sealed class`es, `edit` records / arrays are shared JVM references,
//! every checked operation throws on its trap, and `Decimal` is an exact `BigDecimal`.

#![forbid(unsafe_code)]

use sal_mir::mir::{MirModule, MirType};
use sal_core::ast::Module;
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

#[path = "kotlin_agg.rs"]
mod kotlin_agg;

#[path = "kotlin_call.rs"]
mod kotlin_call;

#[path = "kotlin_check.rs"]
mod kotlin_check;

#[path = "kotlin_expr.rs"]
mod kotlin_expr;

#[path = "kotlin_names.rs"]
mod kotlin_names;

#[path = "kotlin_p111.rs"]
mod kotlin_p111;

#[path = "kotlin_proved.rs"]
mod kotlin_proved;

#[path = "kotlin_rt.rs"]
mod kotlin_rt;

#[path = "kotlin_stmt.rs"]
mod kotlin_stmt;

use super::mir_common::{
    MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, mir_ident_mangle, mir_uses_decimal, mir_uses_views, topo_type_order,
};
use super::common::{check_module_ast_aliasing, unsupported};
use super::mir_common::{is_hash_fn, mir_uses_text};
use super::p112_views::check_module_view_places;
use super::EmitError;
use sal_core::targets::TargetId;
use sal_mir::elide::{ElisionReport, PlainLowering, ProvedNodes, elide_proved_for_target, link_proved};
use sal_mir::facts::ProvedFacts;

pub const TARGET: &str = "kotlin";

pub fn kt_ident(name: &str) -> String {
    match name {
        "as" | "break" | "class" | "continue" | "do" | "else" | "false" | "for" | "fun"
        | "if" | "in" | "interface" | "is" | "null" | "object" | "package" | "return" | "super"
        | "this" | "throw" | "true" | "try" | "typealias" | "typeof" | "val" | "var" | "when"
        | "while" => format!("`{name}`"),
        _ => name.to_string(),
    }
}

/// Kotlin identifier of a `SAL-MIR` function / record / choice / variant name (namespaced names
/// are mangled exactly like the native linkers, `$` in proved clones becomes `__sal_<suffix>_`,
/// and user names starting with `__sal_` are escaped to `__sal_u__sal_` so they never collide).
// @sace-calls mir_ident_mangle
pub fn kt_name(name: &str) -> String {
    if let Some((base, suffix)) = name.split_once('$') {
        return format!("__sal_{suffix}_{}", mir_ident_mangle(base));
    }
    let mangled = mir_ident_mangle(name);
    if mangled.starts_with("__sal_") {
        return format!("__sal_u{mangled}");
    }
    kt_ident(&mangled)
}

const fn kt_int_type(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Byte",
        IntWidth::Int16 => "Short",
        IntWidth::Int32 => "Int",
        IntWidth::Int64 => "Long",
        IntWidth::UInt8 => "UByte",
        IntWidth::UInt16 => "UShort",
        IntWidth::UInt32 => "UInt",
        IntWidth::UInt64 | IntWidth::Int128 | IntWidth::UInt128 => "ULong",
    }
}

// @sace-calls view_type
// @sace-calls kt_int_type
pub fn kt_type(ty: &MirType) -> Result<String, EmitError> {
    Ok(match ty {
        MirType::Int(w) => kt_int_type(*w).to_string(),
        MirType::Float32 => "Float".to_string(),
        MirType::Float64 => "Double".to_string(),
        MirType::Decimal => "BigDecimal".to_string(),
        MirType::Bool => "Boolean".to_string(),
        MirType::String => "String".to_string(),
        MirType::Bytes => "ByteArray".to_string(),
        MirType::Unit => "Unit".to_string(),
        MirType::Record(n) | MirType::Choice(n) => kt_name(n),
        MirType::Array(_, 0) => return Err(unsupported(TARGET, "zero-length Array")),
        MirType::Array(elem, _) => format!("Array<{}>", kt_type(elem)?),
        MirType::Slice(elem) => super::p112_views::view_type(TARGET, &kt_type(elem)?),
        other => return Err(unsupported(TARGET, format!("type `{other:?}`"))),
    })
}

/// Units, records, choices and (non-hash) externs, in deterministic declaration order.
// @sace-calls emit_kt_record
// @sace-calls emit_kt_choice
fn emit_decls(out: &mut String, mir: &MirModule) -> Result<(), EmitError> {
    for (name, ty) in &mir.units {
        let _ = writeln!(out, "typealias {} = {}\n", kt_name(name), kt_type(ty)?);
    }
    for (name, is_choice) in topo_type_order(mir, TARGET)? {
        match (mir.choices.get(name), mir.records.get(name)) {
            (Some(c), _) if is_choice => kotlin_agg::emit_kt_choice(out, c)?,
            (_, Some(r)) if !is_choice => kotlin_agg::emit_kt_record(out, r)?,
            _ => return Err(unsupported(TARGET, format!("unknown type `{name}`"))),
        }
    }
    let mut externs: Vec<_> = mir.externs.iter().filter(|e| !is_hash_fn(&e.name)).collect();
    externs.sort_by(|a, b| a.name.cmp(&b.name));
    for e in externs {
        let mut params = Vec::with_capacity(e.params.len());
        for p in &e.params {
            params.push(format!("{}: {}", kt_ident(&p.name), kt_type(&p.ty)?));
        }
        let _ = writeln!(out, "external fun {}({}): {}\n", kt_name(&e.name), params.join(", "), kt_type(&e.ret)?);
    }
    Ok(())
}

/// Prints `mir` (already gated) as one Kotlin source file, dropping the checks of `proved`.
// @sace-calls emit_kt_arith_rt
// @sace-calls emit_kt_decimal_rt
// @sace-calls emit_kt_fn
// @sace-calls mir_uses_text
// @sace-calls attach_view_helpers
// @sace-calls attach_hash_helpers
fn emit_mir(mir: &MirModule, proved: &ProvedNodes) -> Result<String, EmitError> {
    let mut out = String::from("// Generated by SAL Stage 0 — Kotlin checked executable source\n\n");
    let uses_dec = mir_uses_decimal(mir) || mir.units.values().any(|t| mir.contains_decimal(t));
    let has_fn = !mir.functions.is_empty();
    if uses_dec {
        out.push_str("import java.math.BigDecimal\nimport java.math.BigInteger\nimport java.math.RoundingMode\n\n");
    }
    if has_fn {
        kotlin_rt::emit_kt_arith_rt(&mut out);
        if uses_dec {
            kotlin_rt::emit_kt_decimal_rt(&mut out);
        }
    }
    if has_fn || !mir.records.is_empty() || !mir.choices.is_empty() {
        out.push_str(kotlin_agg::KT_EQ_RT);
    }
    emit_decls(&mut out, mir)?;
    // Name order, like the declarations: the output never depends on source order.
    let mut functions: Vec<_> = mir.functions.iter().collect();
    functions.sort_by(|a, b| a.name.cmp(&b.name));
    for f in functions {
        kotlin_stmt::emit_kt_fn(&mut out, f, mir, proved)?;
    }
    let views = mir_uses_views(mir) || mir_uses_text(mir);
    let out = super::p112_views::attach_view_helpers(TARGET, out, views);
    Ok(super::p112::attach_hash_helpers(TARGET, out, mir_hash_use(mir)))
}

/// Emit `module` for `kotlin` (`emit::emit_module` dispatches here): `SAL-MIR` lowering,
/// [`gate_mir`] (driven by `TargetProfile`), AST aliasing / view checks, then printing.
// @sace-calls explain
// @sace-calls gate_mir
// @sace-calls check_module_ast_aliasing
// @sace-calls check_module_view_places
// @sace-calls emit_mir
pub fn emit_kotlin_from_module(module: &Module) -> Result<String, EmitError> {
    let mir = lower_for_emit(module, TARGET).map_err(|e| kotlin_check::explain(module, e))?;
    gate_mir(&mir, TARGET, &MirTargetFeatures::from_target(TargetId::Kotlin))?;
    check_module_ast_aliasing(module, TARGET)?;
    check_module_view_places(module, TARGET)?;
    emit_mir(&mir, &ProvedNodes::new())
}

/// `sal emit kotlin --proofs`: `module` resolved for [`TargetId::Kotlin`], its certified
/// contract clauses dropped by [`elide_proved_for_target`] (facts verify against the
/// Kotlin-resolved `FIR` hash, so a `target(kotlin)` override checks its own body), lowered and
/// gated like [`emit_kotlin_from_module`], then printed with every check [`link_proved`]
/// certified in that very `SAL-MIR` emitted as the direct operation. Every Kotlin `fun` is
/// public, so no function is internal: `requires` clauses always stay checked. Only `Certified`
/// facts elide body checks; `allow_smt` (`--elide=smt`) admits `SmtChecked` ones for contract
/// clauses only. Returns the source, the elision report (dropped clauses, ignored facts) and
/// one line per function with certified body checks.
///
/// # Errors
/// [`EmitError::Unsupported`] exactly when [`emit_kotlin_from_module`] would fail.
// @sace-calls elide_proved_for_target
// @sace-calls lower_for_emit
// @sace-calls link_proved
// @sace-calls explain
// @sace-calls gate_mir
// @sace-calls check_module_ast_aliasing
// @sace-calls check_module_view_places
// @sace-calls emit_mir
pub fn emit_kotlin_with_proofs(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> Result<(String, ElisionReport, Vec<String>), EmitError> {
    let resolved = sal_core::resolve_module_for_target_cow(module, TargetId::Kotlin);
    let el = elide_proved_for_target(&resolved, TargetId::Kotlin, facts, None, allow_smt);
    let mut mir = lower_for_emit(&el.module, TARGET).map_err(|e| kotlin_check::explain(&el.module, e))?;
    let link = link_proved(&mut mir, &el, None, &mut PlainLowering).map_err(|e| unsupported(TARGET, e.to_string()))?;
    gate_mir(&mir, TARGET, &MirTargetFeatures::from_target(TargetId::Kotlin))?;
    check_module_ast_aliasing(&resolved, TARGET)?;
    check_module_view_places(&resolved, TARGET)?;
    Ok((emit_mir(&mir, &link.nodes)?, el.report, link.lines))
}

//! Kotlin/JVM 21 source emitter over `SAL-MIR`: the checked module is lowered once by
//! [`lower_for_emit`], screened by the Kotlin pre-gate (`kotlin_check`) and [`gate_mir`], then
//! printed straight from the [`MirModule`]. Records are `data class`es with deep-copying value
//! semantics, choices are `sealed class`es, `edit` records / arrays are shared JVM references,
//! every checked operation throws on its trap, and `Decimal` is an exact `BigDecimal`.

#![forbid(unsafe_code)]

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

#[path = "kotlin_rt.rs"]
mod kotlin_rt;

#[path = "kotlin_stmt.rs"]
mod kotlin_stmt;

use super::mir_common::{
    MirTargetFeatures, gate_mir, lower_for_emit, mir_hash_use, mir_ident_mangle, mir_uses_decimal, mir_uses_views, topo_type_order,
};
use super::{EmitError, unsupported};
use sal_mir::mir::{MirModule, MirType};
use sal_core::ast::Module;
use sal_core::numeric::IntWidth;
use std::fmt::Write as _;

pub const TARGET: &str = "kotlin";

/// Kotlin lowers every scalar width, `Decimal`, UTF-8 `String`, payload choices, `match`,
/// recursion, effects, structural `hash`, `Slice<T>` views and externs. `Bytes` values are
/// `ByteArray`s (no runtime builtin can build or mutate one, so they are shared, never copied);
/// `Own<T>`, typed containers, handles and every runtime builtin but the `String` / `Decimal`
/// ones fail closed (`kotlin_check` first, with SAL names, then [`gate_mir`]).
const KOTLIN_FEATURES: MirTargetFeatures = MirTargetFeatures {
    allow_128bit: false, allow_64bit: true, allow_decimal: true, allow_string: true, allow_bytes: true,
    allow_choice_payload: true, allow_match: true, allow_recursion: true, allow_impure: true,
    allow_hash: true, allow_slice_scalar: true, allow_slice_agg: true, allow_own: false,
    allow_containers: false, allow_externs: true,
};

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
/// are mangled exactly like the native linkers).
// @sace-calls mir_ident_mangle
pub fn kt_name(name: &str) -> String {
    kt_ident(&mir_ident_mangle(name))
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
    for (name, is_choice) in topo_type_order(mir) {
        match (mir.choices.get(name), mir.records.get(name)) {
            (Some(c), _) if is_choice => kotlin_agg::emit_kt_choice(out, c)?,
            (_, Some(r)) if !is_choice => kotlin_agg::emit_kt_record(out, r)?,
            _ => return Err(unsupported(TARGET, format!("unknown type `{name}`"))),
        }
    }
    let mut externs: Vec<_> = mir.externs.iter().filter(|e| !kotlin_check::HASH_EXTERNS.contains(&e.name.as_str())).collect();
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

/// Prints `mir` (already gated) as one Kotlin source file.
// @sace-calls emit_kt_arith_rt
// @sace-calls emit_kt_decimal_rt
// @sace-calls emit_kt_fn
// @sace-calls uses_text
// @sace-calls attach_view_helpers
// @sace-calls attach_hash_helpers
fn emit_mir(mir: &MirModule) -> Result<String, EmitError> {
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
        kotlin_stmt::emit_kt_fn(&mut out, f, mir)?;
    }
    let views = mir_uses_views(mir) || kotlin_check::uses_text(mir);
    let out = super::p112_views::attach_view_helpers(TARGET, out, views);
    Ok(super::p112::attach_hash_helpers(TARGET, out, mir_hash_use(mir)))
}

/// Emit `module` for `kotlin` (`emit::emit_module` dispatches here): source-level `edit` /
/// aliasing checks, `SAL-MIR` lowering, the Kotlin heap pre-gate, [`gate_mir`], then printing.
// @sace-calls check_source
// @sace-calls explain
// @sace-calls check_mir
// @sace-calls emit_mir
pub fn emit_kotlin_from_module(module: &Module) -> Result<String, EmitError> {
    kotlin_check::check_source(module)?;
    let mir = lower_for_emit(module, TARGET).map_err(|e| kotlin_check::explain(module, e))?;
    kotlin_check::check_mir(&mir)?;
    gate_mir(&mir, TARGET, &KOTLIN_FEATURES)?;
    emit_mir(&mir)
}

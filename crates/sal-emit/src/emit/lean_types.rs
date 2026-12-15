//! `FIR` types as Lean 4 types for `sal emit lean`: fixed-width integers are Lean's `IntN` /
//! `UIntN`, records are `structure`s, choices `inductive`s, `Option<T>` is `Option T`,
//! `Result<T, E>` is `SalRt.SalResult T E`, arrays and slices are `Array T`. Every declared type
//! gets an explicit `Inhabited` instance whose `default` is exactly SAL's zero value.

#![forbid(unsafe_code)]

use super::lean_names::{LeanFir, LeanVars, lean_bind_local, lean_decl_name, lean_ident, lean_ref};
use super::{EmitError, lean_unsupported};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirChoice, FirModule, FirPattern, FirRecord, FirType};
use sal_mir::mir::MirChoiceOrigin;
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// Lean core type names a SAL record or choice may not take (they would shadow the prelude).
pub(super) const LEAN_CORE_TYPES: &[&str] = &[
    "Array", "Bool", "Except", "Int", "Int8", "Int16", "Int32", "Int64", "List", "Nat", "Option", "Prod",
    "SalRt", "String", "UInt8", "UInt16", "UInt32", "UInt64", "Unit",
];

/// `I8` .. `U64`: the suffix of the `SalRt` per-width definitions.
#[must_use]
pub(super) const fn int_tag(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "I8",
        IntWidth::Int16 => "I16",
        IntWidth::Int32 => "I32",
        IntWidth::Int64 => "I64",
        IntWidth::Int128 => "I128",
        IntWidth::UInt8 => "U8",
        IntWidth::UInt16 => "U16",
        IntWidth::UInt32 => "U32",
        IntWidth::UInt64 => "U64",
        IntWidth::UInt128 => "U128",
    }
}

/// The Lean machine-integer type of a width.
#[must_use]
pub(super) const fn int_lean(w: IntWidth) -> &'static str {
    match w {
        IntWidth::Int8 => "Int8",
        IntWidth::Int16 => "Int16",
        IntWidth::Int32 => "Int32",
        IntWidth::Int64 => "Int64",
        IntWidth::UInt8 => "UInt8",
        IntWidth::UInt16 => "UInt16",
        IntWidth::UInt32 => "UInt32",
        IntWidth::Int128 => "SalRt.I128",
        IntWidth::UInt128 => "SalRt.U128",
        IntWidth::UInt64 => "UInt64",
    }
}

/// The bit width of a width.
#[must_use]
pub(super) const fn int_bits(w: IntWidth) -> u32 {
    match w {
        IntWidth::Int8 | IntWidth::UInt8 => 8,
        IntWidth::Int16 | IntWidth::UInt16 => 16,
        IntWidth::Int32 | IntWidth::UInt32 => 32,
        IntWidth::Int64 | IntWidth::UInt64 => 64,
        IntWidth::Int128 | IntWidth::UInt128 => 128,
    }
}

/// How a `FIR` choice is rendered.
pub(super) enum ChoiceKind<'a> {
    /// `__sal_opt_<T>`: `None` (tag 0) / `Some { value }` (tag 1) → `Option T`.
    Option(&'a FirType),
    /// `__sal_res_<T>_S<E>`: `Ok { value }` (tag 0) / `Err { error }` (tag 1) → `SalRt.SalResult T E`.
    Result(&'a FirType, &'a FirType),
    /// A user `choice` → an `inductive`.
    User(&'a FirChoice),
}

/// The single payload type of variant `tag` of `c`.
// @sace-calls lean_unsupported
fn lean_payload(c: &FirChoice, tag: i64) -> Result<&FirType, EmitError> {
    c.variants
        .iter()
        .find(|v| v.tag == tag)
        .and_then(|v| match v.fields.as_slice() {
            [(_, ty)] => Some(ty),
            _ => None,
        })
        .ok_or_else(|| lean_unsupported(format!("synthesized choice `{}` without a tag-{tag} payload", c.name)))
}

// @sace-calls of_variants
/// The built-in origin of `FIR` choice `c`: `FIR` keeps no `SAL-MIR` origin, so it is read off the
/// variant spelling (see [`MirChoiceOrigin::of_variants`]; a user `__sal_opt_*` choice stays a user type).
fn lean_choice_origin(c: &FirChoice) -> MirChoiceOrigin {
    MirChoiceOrigin::of_variants(&c.name, c.variants.iter().map(|v| v.name.as_str()))
}

/// Classifies choice `name` of `fir`.
// @sace-calls lean_choice_origin
// @sace-calls lean_payload
// @sace-calls lean_unsupported
pub(super) fn choice_kind<'a>(fir: &'a FirModule, name: &str) -> Result<ChoiceKind<'a>, EmitError> {
    let c = fir.choices.get(name).ok_or_else(|| lean_unsupported(format!("undeclared choice `{name}`")))?;
    match lean_choice_origin(c) {
        MirChoiceOrigin::Option => Ok(ChoiceKind::Option(lean_payload(c, 1)?)),
        MirChoiceOrigin::Result => Ok(ChoiceKind::Result(lean_payload(c, 0)?, lean_payload(c, 1)?)),
        MirChoiceOrigin::User | MirChoiceOrigin::ClosureFamily => Ok(ChoiceKind::User(c)),
    }
}

/// The Lean type of `ty`.
// @sace-calls choice_kind
// @sace-calls int_lean
// @sace-calls lean_ref
pub(super) fn lean_type(fir: &LeanFir<'_>, ty: &FirType) -> Result<String, EmitError> {
    Ok(match ty {
        FirType::Unit => "Unit".to_string(),
        FirType::Bool => "Bool".to_string(),
        FirType::Int(w) => int_lean(*w).to_string(),
        FirType::Record(n) => lean_ref(fir, n),
        FirType::Choice(n) => match choice_kind(fir, n)? {
            ChoiceKind::Option(t) => format!("(Option {})", lean_type(fir, t)?),
            ChoiceKind::Result(t, e) => format!("(SalRt.SalResult {} {})", lean_type(fir, t)?, lean_type(fir, e)?),
            ChoiceKind::User(_) => lean_ref(fir, n),
        },
        FirType::Array(t, _) | FirType::Slice(t) => format!("(Array {})", lean_type(fir, t)?),
        FirType::Tuple(ts) if ts.is_empty() => "Unit".to_string(),
        FirType::Tuple(ts) => {
            let parts = ts.iter().map(|t| lean_type(fir, t)).collect::<Result<Vec<_>, _>>()?;
            format!("({})", parts.join(" × "))
        }
    })
}

/// SAL's zero value of `ty` (`FIR` `Default`): `0`, `false`, tag 0 with zero payloads, and
/// fixed arrays of zeros.
pub(super) fn lean_default(fir: &LeanFir<'_>, ty: &FirType) -> Result<String, EmitError> {
    Ok(match ty {
        FirType::Unit => "()".to_string(),
        FirType::Bool => "false".to_string(),
        FirType::Int(w) => format!("(0 : {})", int_lean(*w)),
        FirType::Array(t, n) => format!("(Array.replicate {n} {})", lean_default(fir, t)?),
        FirType::Slice(_) => format!("(#[] : {})", lean_type(fir, ty)?),
        FirType::Tuple(ts) if ts.is_empty() => "()".to_string(),
        FirType::Tuple(ts) => {
            let parts = ts.iter().map(|t| lean_default(fir, t)).collect::<Result<Vec<_>, _>>()?;
            format!("({})", parts.join(", "))
        }
        FirType::Record(_) | FirType::Choice(_) => format!("(_root_.Inhabited.default : {})", lean_type(fir, ty)?),
    })
}

/// Declared types `ty` mentions directly (through `Option` / `Result` / arrays / tuples).
fn lean_type_deps(fir: &FirModule, ty: &FirType, out: &mut Vec<String>) -> Result<(), EmitError> {
    match ty {
        FirType::Record(n) => out.push(n.clone()),
        FirType::Choice(n) => match choice_kind(fir, n)? {
            ChoiceKind::Option(t) => lean_type_deps(fir, t, out)?,
            ChoiceKind::Result(t, e) => {
                lean_type_deps(fir, t, out)?;
                lean_type_deps(fir, e, out)?;
            }
            ChoiceKind::User(_) => out.push(n.clone()),
        },
        FirType::Array(t, _) | FirType::Slice(t) => lean_type_deps(fir, t, out)?,
        FirType::Tuple(ts) => {
            for t in ts {
                lean_type_deps(fir, t, out)?;
            }
        }
        FirType::Unit | FirType::Bool | FirType::Int(_) => {}
    }
    Ok(())
}

/// Depth-first post-order over declared types (dependencies first); recursion is rejected.
// @sace-calls lean_type_deps
// @sace-calls lean_unsupported
fn lean_type_visit(
    fir: &FirModule,
    name: &str,
    active: &mut BTreeSet<String>,
    done: &mut BTreeSet<String>,
    order: &mut Vec<String>,
) -> Result<(), EmitError> {
    if done.contains(name) {
        return Ok(());
    }
    if !active.insert(name.to_string()) {
        return Err(lean_unsupported(format!("recursive type `{name}`")));
    }
    let mut deps = Vec::new();
    if let Some(r) = fir.records.get(name) {
        for (_, t) in &r.fields {
            lean_type_deps(fir, t, &mut deps)?;
        }
    } else if let Some(c) = fir.choices.get(name) {
        for v in &c.variants {
            for (_, t) in &v.fields {
                lean_type_deps(fir, t, &mut deps)?;
            }
        }
    }
    for d in deps {
        lean_type_visit(fir, &d, active, done, order)?;
    }
    active.remove(name);
    done.insert(name.to_string());
    order.push(name.to_string());
    Ok(())
}

// @sace-calls lean_choice_origin
/// Every record and user choice of `fir`, dependencies first.
fn lean_type_order(fir: &FirModule) -> Result<Vec<String>, EmitError> {
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    let user = fir.choices.values().filter(|c| lean_choice_origin(c) == MirChoiceOrigin::User).map(|c| &c.name);
    for name in fir.records.keys().chain(user) {
        lean_type_visit(fir, name, &mut active, &mut done, &mut order)?;
    }
    Ok(order)
}

/// `structure` + zero-value `Inhabited` instance for record `r`.
// @sace-calls lean_decl_name
// @sace-calls lean_ref
// @sace-calls lean_default
// @sace-calls lean_ident
// @sace-calls lean_type
fn lean_record_decl(fir: &LeanFir<'_>, r: &FirRecord, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&r.name);
    let _ = writeln!(out, "structure {name} where");
    let mut zeros = Vec::new();
    for (field, ty) in &r.fields {
        let _ = writeln!(out, "  {} : {}", lean_ident(field), lean_type(fir, ty)?);
        zeros.push(lean_default(fir, ty)?);
    }
    let _ = writeln!(out, "  deriving Repr, DecidableEq, BEq\n");
    let args: String = zeros.iter().map(|z| format!(" {z}")).collect();
    let r_ref = lean_ref(fir, &r.name);
    let _ = writeln!(out, "instance : Inhabited {r_ref} := ⟨{r_ref}.mk{args}⟩\n");
    Ok(())
}

/// `inductive` (variants in tag order) + tag-0 zero-value `Inhabited` instance for choice `c`.
// @sace-calls lean_decl_name
// @sace-calls lean_ref
// @sace-calls lean_default
// @sace-calls lean_ident
// @sace-calls lean_type
// @sace-calls lean_unsupported
fn lean_choice_decl(fir: &LeanFir<'_>, c: &FirChoice, out: &mut String) -> Result<(), EmitError> {
    let name = lean_decl_name(&c.name);
    let mut variants: Vec<_> = c.variants.iter().collect();
    variants.sort_by_key(|v| v.tag);
    let _ = writeln!(out, "inductive {name} where");
    for v in &variants {
        let mut line = format!("  | {}", lean_ident(&v.name));
        for (field, ty) in &v.fields {
            let _ = write!(line, " ({} : {})", lean_ident(field), lean_type(fir, ty)?);
        }
        let _ = writeln!(out, "{line}");
    }
    let _ = writeln!(out, "  deriving Repr, DecidableEq, BEq\n");
    let first = variants.first().ok_or_else(|| lean_unsupported(format!("choice `{}` without variants", c.name)))?;
    let c_ref = lean_ref(fir, &c.name);
    let mut zero = format!("{c_ref}.{}", lean_ident(&first.name));
    for (_, ty) in &first.fields {
        let _ = write!(zero, " {}", lean_default(fir, ty)?);
    }
    let _ = writeln!(out, "instance : Inhabited {c_ref} := ⟨{zero}⟩\n");
    Ok(())
}

/// Every record and user choice of `fir` as Lean declarations, dependencies first.
// @sace-calls lean_choice_decl
// @sace-calls lean_record_decl
// @sace-calls lean_type_order
// @sace-calls lean_unsupported
pub(super) fn lean_type_decls(fir: &LeanFir<'_>, out: &mut String) -> Result<(), EmitError> {
    for name in lean_type_order(fir)? {
        if LEAN_CORE_TYPES.contains(&name.as_str()) {
            return Err(lean_unsupported(format!("a type named `{name}` (shadows a Lean core type)")));
        }
        if let Some(r) = fir.records.get(&name) {
            lean_record_decl(fir, r, out)?;
        } else if let Some(c) = fir.choices.get(&name) {
            lean_choice_decl(fir, c, out)?;
        }
    }
    Ok(())
}

/// The `(ok, err)` Lean types of `Result` choice `n`.
// @sace-calls choice_kind
// @sace-calls lean_type
// @sace-calls lean_unsupported
fn lean_result_types(fir: &LeanFir<'_>, n: &str) -> Result<(String, String), EmitError> {
    match choice_kind(fir, n)? {
        ChoiceKind::Result(t, e) => Ok((lean_type(fir, t)?, lean_type(fir, e)?)),
        _ => Err(lean_unsupported(format!("`{n}` is not a Result"))),
    }
}

/// A record or choice constructor applied to its (rendered) fields in declaration order.
// @sace-calls choice_kind
// @sace-calls lean_ref
// @sace-calls lean_ident
// @sace-calls lean_result_types
// @sace-calls lean_type
// @sace-calls lean_unsupported
pub(super) fn lean_ctor(fir: &LeanFir<'_>, ty: &FirType, variant: Option<&(String, i64)>, fields: &[(String, String)]) -> Result<String, EmitError> {
    let (decl_fields, head, close) = match (ty, variant) {
        (FirType::Record(n), None) => {
            let r = fir.records.get(n).ok_or_else(|| lean_unsupported(format!("undeclared record `{n}`")))?;
            (&r.fields, format!("{}.mk", lean_ref(fir, n)), "")
        }
        (FirType::Choice(n), Some((vname, tag))) => {
            let c = fir.choices.get(n).ok_or_else(|| lean_unsupported(format!("undeclared choice `{n}`")))?;
            let v = c.variants.iter().find(|v| v.tag == *tag).ok_or_else(|| lean_unsupported(format!("variant `{vname}`")))?;
            let (head, close) = match (choice_kind(fir, n)?, tag) {
                (ChoiceKind::Option(_), 0) => return Ok(format!("(_root_.Option.none : {})", lean_type(fir, ty)?)),
                (ChoiceKind::Option(_), _) => ("_root_.Option.some".to_string(), ""),
                (ChoiceKind::Result(..), 0) => (format!("(SalRt.SalResult.ok (β := {})", lean_result_types(fir, n)?.1), ")"),
                (ChoiceKind::Result(..), _) => (format!("(SalRt.SalResult.err (α := {})", lean_result_types(fir, n)?.0), ")"),
                (ChoiceKind::User(_), _) => (format!("{}.{}", lean_ref(fir, n), lean_ident(vname)), ""),
            };
            (&v.fields, head, close)
        }
        _ => return Err(lean_unsupported("a constructor whose type and variant disagree")),
    };
    let mut out = head;
    for (f, _) in decl_fields {
        let x = fields.iter().find(|(g, _)| g == f).ok_or_else(|| lean_unsupported(format!("constructor without field `{f}`")))?;
        out.push(' ');
        out.push_str(&x.1);
    }
    out.push_str(close);
    Ok(out)
}

/// A pattern on choice `choice`, binding its payload variables in `vars`.
// @sace-calls choice_kind
// @sace-calls lean_bind_local
// @sace-calls lean_ref
// @sace-calls lean_ident
// @sace-calls lean_unsupported
pub(super) fn lean_pattern(fir: &LeanFir<'_>, vars: &mut LeanVars, choice: &str, p: &FirPattern) -> Result<String, EmitError> {
    let FirPattern::Variant { name, tag, binds } = p else {
        return match p {
            FirPattern::Wildcard => Ok("_".to_string()),
            _ => Err(lean_unsupported("a literal pattern on a choice")),
        };
    };
    let c = fir.choices.get(choice).ok_or_else(|| lean_unsupported(format!("undeclared choice `{choice}`")))?;
    let v = c.variants.iter().find(|v| v.tag == *tag).ok_or_else(|| lean_unsupported(format!("variant `{name}`")))?;
    let mut out = match (choice_kind(fir, choice)?, tag) {
        (ChoiceKind::Option(_), 0) => "_root_.Option.none".to_string(),
        (ChoiceKind::Option(_), _) => "_root_.Option.some".to_string(),
        (ChoiceKind::Result(..), 0) => "SalRt.SalResult.ok".to_string(),
        (ChoiceKind::Result(..), _) => "SalRt.SalResult.err".to_string(),
        (ChoiceKind::User(_), _) => format!("{}.{}", lean_ref(fir, choice), lean_ident(name)),
    };
    for (f, _) in &v.fields {
        out.push(' ');
        match binds.iter().find(|(bf, _)| bf == f) {
            Some((_, b)) => out.push_str(&lean_bind_local(vars, b)),
            None => out.push('_'),
        }
    }
    Ok(out)
}

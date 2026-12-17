//! `FIR` types as Quint types for `sal emit quint`: records become record aliases, choices
//! become sum types whose variants carry their fields as one record, fixed arrays are `List`s
//! and every `Int*` / `UInt*` width is an unbounded `int` (kept in range by explicit checks).
//! Also the all-zero value of a type and the finite value sets the state-machine harness
//! explores.

use super::quint_names::QuintNames;
use super::{EmitError, quint_unsupported};
use sal_core::numeric::IntWidth;
use sal_mir::fir::{FirModule, FirType};
use std::collections::BTreeSet;
use std::fmt::Write as _;

/// The Quint type of `t` (`Decimal`, `Slice` and the `FIR` 3.2 sequences have no exact Quint
/// model yet and fail closed).
// @sace-calls quint_ty
pub(super) fn quint_type(names: &QuintNames, t: &FirType) -> Result<String, EmitError> {
    Ok(match t {
        FirType::Unit => "()".to_string(),
        FirType::Bool => "bool".to_string(),
        FirType::Int(_) => "int".to_string(),
        FirType::Record(n) | FirType::Choice(n) => names.quint_ty(n)?.to_string(),
        FirType::Array(e, _) => format!("List[{}]", quint_type(names, e)?),
        FirType::Tuple(ts) => {
            let parts: Result<Vec<_>, _> = ts.iter().map(|t| quint_type(names, t)).collect();
            format!("({})", parts?.join(", "))
        }
        FirType::Decimal | FirType::Slice(_) | FirType::List(_) | FirType::Bytes | FirType::String => return Err(quint_unmodeled(t)),
    })
}

/// The fail-closed error for a type without an exact Quint model.
fn quint_unmodeled(t: &FirType) -> EmitError {
    match t {
        FirType::Decimal => quint_unsupported("`Decimal` (no exact Quint model of Decimal128)"),
        FirType::Slice(_) => quint_unsupported("`Slice` views (borrowed, runtime-length)"),
        _ => quint_unsupported("`List` / `Bytes` / `String` sequences (no Quint model yet)"),
    }
}

/// `{ f: T, .. }` for a field list (the payload of a record or a choice variant).
// @sace-calls quint_field
// @sace-calls quint_type
fn quint_fields_type(names: &QuintNames, fields: &[(String, FirType)]) -> Result<String, EmitError> {
    let parts: Result<Vec<_>, EmitError> = fields.iter().map(|(f, t)| Ok(format!("{}: {}", names.quint_field(f), quint_type(names, t)?))).collect();
    Ok(format!("{{ {} }}", parts?.join(", ")))
}

/// The fail-closed error for a record / choice that reaches itself (a `FIR` 3.3 recursive ADT):
/// Quint type aliases and sum types cannot recurse.
fn quint_recursive(n: &str) -> EmitError {
    quint_unsupported(format!("recursive types (`{n}` reaches itself; Quint types cannot recurse)"))
}

// @sace-calls fir_recursive_types
// @sace-calls quint_recursive
/// Fails closed on a recursive record / choice `n` (its default or domain would never end).
fn quint_acyclic(fir: &FirModule, n: &str) -> Result<(), EmitError> {
    if sal_mir::fir::fir_recursive_types(fir).contains(n) { Err(quint_recursive(n)) } else { Ok(()) }
}

/// The record and choice names `t` mentions.
fn quint_type_deps(t: &FirType, out: &mut Vec<String>) {
    match t {
        FirType::Record(n) | FirType::Choice(n) => out.push(n.clone()),
        FirType::Array(e, _) | FirType::Slice(e) | FirType::List(e) => quint_type_deps(e, out),
        FirType::Tuple(ts) => ts.iter().for_each(|t| quint_type_deps(t, out)),
        FirType::Unit | FirType::Bool | FirType::Int(_) | FirType::Decimal | FirType::Bytes | FirType::String => {}
    }
}

/// Writes every record and choice of `fir` as a Quint `type`, dependencies first (a type that
/// reaches itself fails closed: Quint types cannot recurse).
// @sace-calls quint_ctor
// @sace-calls quint_ty
// @sace-calls quint_fields_type
pub(super) fn quint_type_decls(fir: &FirModule, names: &QuintNames, out: &mut String) -> Result<(), EmitError> {
    // @sace-calls quint_type_deps
    // @sace-calls quint_recursive
    fn visit<'a>(fir: &'a FirModule, n: &'a str, active: &mut BTreeSet<&'a str>, done: &mut BTreeSet<&'a str>, order: &mut Vec<&'a str>) -> Result<(), EmitError> {
        if done.contains(n) {
            return Ok(());
        }
        if !active.insert(n) {
            return Err(quint_recursive(n));
        }
        let mut deps = Vec::new();
        let fields = fir.records.get(n).map(|r| r.fields.iter().collect::<Vec<_>>());
        let payloads = fir.choices.get(n).map(|c| c.variants.iter().flat_map(|v| &v.fields).collect::<Vec<_>>());
        fields.or(payloads).unwrap_or_default().into_iter().for_each(|(_, t)| quint_type_deps(t, &mut deps));
        for d in &deps {
            if let Some(k) = fir.records.keys().chain(fir.choices.keys()).find(|k| *k == d) {
                visit(fir, k, active, done, order)?;
            }
        }
        active.remove(n);
        done.insert(n);
        order.push(n);
        Ok(())
    }
    let (mut active, mut done, mut order) = (BTreeSet::new(), BTreeSet::new(), Vec::new());
    for n in fir.records.keys().chain(fir.choices.keys()) {
        visit(fir, n, &mut active, &mut done, &mut order)?;
    }
    for n in order {
        let ty = names.quint_ty(n)?;
        if let Some(r) = fir.records.get(n) {
            if r.fields.is_empty() {
                return Err(quint_unsupported(format!("record `{n}` without fields")));
            }
            let _ = writeln!(out, "  type {ty} = {}", quint_fields_type(names, &r.fields)?);
        } else if let Some(c) = fir.choices.get(n) {
            let mut variants = Vec::new();
            for v in &c.variants {
                let ctor = names.quint_ctor(Some(&c.name), &v.name)?;
                let payload = if v.fields.is_empty() { String::new() } else { format!("({})", quint_fields_type(names, &v.fields)?) };
                variants.push(format!("    | {ctor}{payload}"));
            }
            let _ = writeln!(out, "  type {ty} =\n{}", variants.join("\n"));
        }
    }
    Ok(())
}

/// The all-zero value of `t` (`SAL-MIR` `Zero`: tag 0 for a choice); recursive types fail closed.
// @sace-calls quint_ctor
// @sace-calls quint_field
// @sace-calls quint_acyclic
pub(super) fn quint_default(fir: &FirModule, names: &QuintNames, t: &FirType) -> Result<String, EmitError> {
    let fields = |fs: &[(String, FirType)]| -> Result<String, EmitError> {
        let parts: Result<Vec<_>, EmitError> = fs.iter().map(|(f, t)| Ok(format!("{}: {}", names.quint_field(f), quint_default(fir, names, t)?))).collect();
        Ok(format!("{{ {} }}", parts?.join(", ")))
    };
    Ok(match t {
        FirType::Unit => "()".to_string(),
        FirType::Bool => "false".to_string(),
        FirType::Int(_) => "0".to_string(),
        FirType::Record(n) => {
            quint_acyclic(fir, n)?;
            fields(&fir.records.get(n).ok_or_else(|| quint_unsupported(format!("unknown record `{n}`")))?.fields)?
        }
        FirType::Choice(n) => {
            quint_acyclic(fir, n)?;
            let c = fir.choices.get(n).ok_or_else(|| quint_unsupported(format!("unknown choice `{n}`")))?;
            let v = c.variants.iter().find(|v| v.tag == 0).or_else(|| c.variants.first()).ok_or_else(|| quint_unsupported(format!("empty choice `{n}`")))?;
            let ctor = names.quint_ctor(Some(n), &v.name)?;
            if v.fields.is_empty() { ctor.to_string() } else { format!("{ctor}({})", fields(&v.fields)?) }
        }
        FirType::Array(e, n) => {
            let d = quint_default(fir, names, e)?;
            if *n <= 16 { format!("[{}]", vec![d; *n].join(", ")) } else { format!("range(0, {n}).foldl([], (salL, salI) => salL.append({d}))") }
        }
        FirType::Tuple(ts) => {
            let parts: Result<Vec<_>, _> = ts.iter().map(|t| quint_default(fir, names, t)).collect();
            format!("({})", parts?.join(", "))
        }
        FirType::Decimal | FirType::Slice(_) | FirType::List(_) | FirType::Bytes | FirType::String => return Err(quint_unmodeled(t)),
    })
}

/// Name of the range predicate of `w` (`salInI64`, `salInU8`, ...).
pub(super) fn quint_in_range(w: IntWidth) -> String {
    format!("salIn{}{}", if w.is_signed() { "I" } else { "U" }, w.bit_width())
}

/// `pure def salIn<W>(x: int): bool`: the exact value range of `w`.
// @sace-calls quint_in_range
pub(super) fn quint_in_range_def(w: IntWidth) -> String {
    let (lo, hi) = if w.is_signed() { (w.min_val().to_string(), w.max_val().to_string()) } else { ("0".to_string(), w.max_u128().to_string()) };
    format!("  pure def {}(x: int): bool = {lo} <= x and x <= {hi}\n", quint_in_range(w))
}

/// The finite set of values of `t` the harness explores: every `Bool`, unit and variant, and
/// the integers of `ints` each width admits. Arrays, `Decimal`, `Slice` and recursive types
/// fail closed.
// @sace-calls quint_ctor
// @sace-calls quint_type
// @sace-calls quint_product
// @sace-calls quint_acyclic
pub(super) fn quint_domain(fir: &FirModule, names: &QuintNames, t: &FirType, ints: (i64, i64), depth: &mut u32) -> Result<String, EmitError> {
    Ok(match t {
        FirType::Unit => "Set(())".to_string(),
        FirType::Bool => "Set(false, true)".to_string(),
        FirType::Int(w) => {
            let wmax = if *w == IntWidth::UInt128 { i128::MAX } else { w.max_val() };
            let (lo, hi) = (i128::from(ints.0).max(w.min_val()), i128::from(ints.1).min(wmax));
            if lo > hi {
                // An empty set would leave `step` no action to pick (a deadlock, not a model).
                return Err(quint_unsupported(format!("an `--int-domain` of {}..={} that admits no `{w:?}` action payload", ints.0, ints.1)));
            }
            format!("({lo}).to({hi})")
        }
        FirType::Record(n) => {
            quint_acyclic(fir, n)?;
            let r = fir.records.get(n).ok_or_else(|| quint_unsupported(format!("unknown record `{n}`")))?;
            quint_product(fir, names, &r.fields, &|rec, _| rec.to_string(), ints, depth)?
        }
        FirType::Choice(n) => {
            quint_acyclic(fir, n)?;
            let c = fir.choices.get(n).ok_or_else(|| quint_unsupported(format!("unknown choice `{n}`")))?;
            let (mut bare, mut sets) = (Vec::new(), Vec::new());
            for var in &c.variants {
                let ctor = names.quint_ctor(Some(n), &var.name)?;
                if var.fields.is_empty() {
                    bare.push(ctor.to_string());
                } else {
                    sets.push(quint_product(fir, names, &var.fields, &|rec, _| format!("{ctor}({rec})"), ints, depth)?);
                }
            }
            let mut all = if bare.is_empty() { Vec::new() } else { vec![format!("Set({})", bare.join(", "))] };
            all.extend(sets);
            let first = all.first().cloned().ok_or_else(|| quint_unsupported(format!("empty choice `{n}`")))?;
            all.iter().skip(1).fold(first, |acc, s| format!("{acc}.union({s})"))
        }
        FirType::Tuple(ts) => {
            let fields: Vec<(String, FirType)> = ts.iter().enumerate().map(|(i, t)| (format!("t{i}"), t.clone())).collect();
            quint_product(fir, names, &fields, &|_, vars| format!("({})", vars.join(", ")), ints, depth)?
        }
        FirType::Array(..) | FirType::Decimal | FirType::Slice(_) | FirType::List(_) | FirType::Bytes | FirType::String => {
            return Err(quint_unsupported(format!("a state-machine action holding `{}` (no finite Quint enumeration)", quint_type(names, t)?)));
        }
    })
}

/// One `build(record, vars)` value per combination of field values (`record` is the
/// `{ f: v, .. }` literal over the bound variables `vars`).
fn quint_product(
    fir: &FirModule,
    names: &QuintNames,
    fields: &[(String, FirType)],
    build: &dyn Fn(&str, &[String]) -> String,
    ints: (i64, i64),
    depth: &mut u32,
) -> Result<String, EmitError> {
    let mut sets = Vec::new();
    for (f, t) in fields {
        let set = quint_domain(fir, names, t, ints, depth)?;
        *depth += 1;
        sets.push((names.quint_field(f), set, format!("salV{depth}")));
    }
    let vars: Vec<String> = sets.iter().map(|(_, _, v)| v.clone()).collect();
    let record = format!("{{ {} }}", sets.iter().map(|(f, _, v)| format!("{f}: {v}")).collect::<Vec<_>>().join(", "));
    let Some(((_, last_set, last_v), rest)) = sets.split_last() else {
        return Err(quint_unsupported("an action payload without fields"));
    };
    let inner = format!("{last_set}.map({last_v} => {})", build(&record, &vars));
    Ok(rest.iter().rev().fold(inner, |acc, (_, set, v)| format!("{set}.map({v} => {acc}).flatten()")))
}

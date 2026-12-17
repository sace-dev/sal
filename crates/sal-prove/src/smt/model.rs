//! Solver models: a `(get-value (..))` response decoded into concrete parameter values
//! ([`FirVal`]), and conversion to `sal-prop` [`PropValue`]s for JIT law replay.

use super::sexpr::{Sx, parse_sx};
use super::term_eval::{TVal, tv_eval, tv_signed};
use super::vc::SmtParam;
use super::{Leaf, LeafSort};
use crate::interp::FirVal;
use sal_mir::fir::{FirModule, FirType};
use sal_prop::PropValue;
use std::collections::BTreeMap;

/// Largest slice a model may describe (longer slices are not replayed).
const MODEL_MAX_SLICE: i128 = 64;

/// Every leaf constant of `params`, in order (the `get-value` request).
#[must_use]
pub fn model_request(params: &[SmtParam]) -> String {
    let names: Vec<&str> = params.iter().flat_map(|p| p.leaves.iter().map(|l| l.term.as_str())).collect();
    format!("(get-value ({}))", names.join(" "))
}

/// Parses a `get-value` response `((name value) ..)` into ground values.
///
/// # Errors
/// A malformed response or a value the term evaluator cannot read (e.g. `as-array`).
// @sace-calls parse_sx
// @sace-calls tv_eval
pub fn parse_model(text: &str) -> Result<BTreeMap<String, TVal>, String> {
    let mut out = BTreeMap::new();
    for top in parse_sx(text)? {
        for pair in top.list().ok_or("model is not a list")? {
            let [Sx::Atom(name), value] = pair.list().ok_or("model entry is not a pair")? else { return Err("bad model entry".into()) };
            out.insert(name.clone(), tv_eval(value, &BTreeMap::new())?);
        }
    }
    Ok(out)
}

/// The model value of the next leaf.
fn model_next(leaves: &mut std::slice::Iter<'_, Leaf>, m: &BTreeMap<String, TVal>) -> Result<TVal, String> {
    let l = leaves.next().ok_or("model leaf count")?;
    m.get(&l.term).cloned().ok_or_else(|| format!("no model value for {}", l.term))
}

// @sace-calls dec_from_fixed_text
/// Decodes one value of `ty` from `leaves` (consumed in layout order).
// @sace-calls tv_signed
// @sace-calls model_next
// @sace-calls seq_elem_ty
fn model_value(fir: &FirModule, ty: &FirType, leaves: &mut std::slice::Iter<'_, Leaf>, m: &BTreeMap<String, TVal>) -> Result<FirVal, String> {
    let int = |v: TVal| -> Result<i128, String> {
        match v {
            TVal::Int(i) => Ok(i),
            TVal::Bv(x, w) => Ok(tv_signed(x, w)),
            other => Err(format!("expected an integer, got {other:?}")),
        }
    };
    Ok(match ty {
        FirType::Unit => FirVal::Unit,
        FirType::Bool => FirVal::Bool(matches!(model_next(leaves, m)?, TVal::Bool(true))),
        FirType::Decimal => {
            let v = match model_next(leaves, m)? {
                TVal::Big(d) => d,
                v => int(v)?.to_string(),
            };
            FirVal::Dec(sal_mir::fir::dec_from_fixed_text(&v).ok_or_else(|| format!("model value {v} is no `Decimal128`"))?)
        }
        FirType::Int(w) => {
            let v = int(model_next(leaves, m)?)?;
            FirVal::Int(crate::interp::interp_wrap(v, *w), *w)
        }
        FirType::Record(n) => {
            let r = fir.records.get(n).ok_or("record")?;
            FirVal::Rec(n.clone(), r.fields.iter().map(|(_, t)| model_value(fir, t, leaves, m)).collect::<Result<_, _>>()?)
        }
        FirType::Choice(n) => {
            let c = fir.choices.get(n).ok_or("choice")?;
            let tag = int(model_next(leaves, m)?)?;
            let mut chosen = None;
            for v in &c.variants {
                let vals: Vec<FirVal> = v.fields.iter().map(|(_, t)| model_value(fir, t, leaves, m)).collect::<Result<_, _>>()?;
                if i128::from(v.tag) == tag {
                    chosen = Some(FirVal::Choice(n.clone(), v.tag, vals));
                }
            }
            chosen.ok_or_else(|| format!("model tag {tag} is no variant of {n}"))?
        }
        FirType::Array(t, n) => FirVal::Array((0..*n).map(|_| model_value(fir, t, leaves, m)).collect::<Result<_, _>>()?),
        FirType::Tuple(ts) => FirVal::Tuple(ts.iter().map(|t| model_value(fir, t, leaves, m)).collect::<Result<_, _>>()?),
        FirType::Slice(t) => {
            let len = int(model_next(leaves, m)?)?;
            if !(0..=MODEL_MAX_SLICE).contains(&len) {
                return Err(format!("model slice length {len} not replayable"));
            }
            let arrays: Vec<TVal> = super::layout(fir, t)?.iter().map(|_| model_next(leaves, m)).collect::<Result<_, _>>()?;
            let mut elems = Vec::new();
            for i in 0..len {
                let leaf_vals: BTreeMap<String, TVal> = arrays
                    .iter()
                    .enumerate()
                    .map(|(k, a)| {
                        let v = match a {
                            TVal::Arr { default, entries } => entries.get(&i).cloned().unwrap_or_else(|| (**default).clone()),
                            other => other.clone(),
                        };
                        (format!("e{k}"), v)
                    })
                    .collect();
                let names: Vec<Leaf> = (0..arrays.len()).map(|k| Leaf { term: format!("e{k}"), sort: LeafSort::Bool }).collect();
                elems.push(model_value(fir, t, &mut names.iter(), &leaf_vals)?);
            }
            FirVal::Slice(elems)
        }
        FirType::List(_) | FirType::Bytes | FirType::String => {
            let elem = super::encode_seq::seq_elem_ty(ty).ok_or("sequence element type")?;
            let (len, off) = (int(model_next(leaves, m)?)?, int(model_next(leaves, m)?)?);
            if !(0..=MODEL_MAX_SLICE).contains(&len) {
                return Err(format!("model sequence length {len} not replayable"));
            }
            let arr = model_next(leaves, m)?;
            let one = [Leaf { term: "e".to_string(), sort: LeafSort::Bool }];
            let mut elems = Vec::new();
            for k in off..off + len {
                let v = match &arr {
                    TVal::Arr { default, entries } => entries.get(&k).cloned().unwrap_or_else(|| (**default).clone()),
                    other => other.clone(),
                };
                elems.push(model_value(fir, &elem, &mut one.iter(), &BTreeMap::from([("e".to_string(), v)]))?);
            }
            FirVal::Slice(elems)
        }
    })
}

// @sace-calls model_value
/// Decodes every parameter of a query from a model.
///
/// # Errors
/// A missing or ill-sorted model value.
pub fn decode_params(fir: &FirModule, params: &[SmtParam], m: &BTreeMap<String, TVal>) -> Result<Vec<FirVal>, String> {
    params.iter().map(|p| model_value(fir, &p.ty, &mut p.leaves.iter(), m)).collect()
}

/// A `sal-prop` value (a law counterexample) as the `FIR` value the reference interpreter takes:
/// the inverse of [`to_prop_value`] (fields in declaration order, a `Slice` stays a slice).
#[must_use]
pub fn from_prop_value(v: &PropValue) -> FirVal {
    match v {
        PropValue::Unit => FirVal::Unit,
        PropValue::Bool(b) => FirVal::Bool(*b),
        PropValue::Int(x, w) => FirVal::Int(*x, *w),
        PropValue::Record(n, fs) => FirVal::Rec(n.clone(), fs.iter().map(|(_, v)| from_prop_value(v)).collect()),
        PropValue::Choice(n, _, tag, fs) => FirVal::Choice(n.clone(), *tag, fs.iter().map(|(_, v)| from_prop_value(v)).collect()),
        PropValue::Array(vs) => FirVal::Array(vs.iter().map(from_prop_value).collect()),
        PropValue::Slice(vs) => FirVal::Slice(vs.iter().map(from_prop_value).collect()),
    }
}

/// A concrete value as a `sal-prop` value (for JIT harness replay); the inverse of
/// [`from_prop_value`].
///
/// # Errors
/// Tuples are not law parameters; a record or variant `fir` does not declare.
pub fn to_prop_value(fir: &FirModule, v: &FirVal) -> Result<PropValue, String> {
    Ok(match v {
        FirVal::Unit => PropValue::Unit,
        FirVal::Bool(b) => PropValue::Bool(*b),
        FirVal::Int(x, w) => PropValue::Int(*x, *w),
        FirVal::Rec(n, vs) => {
            let r = fir.records.get(n).ok_or("record")?;
            PropValue::Record(n.clone(), r.fields.iter().zip(vs).map(|((f, _), v)| Ok((f.clone(), to_prop_value(fir, v)?))).collect::<Result<_, String>>()?)
        }
        FirVal::Choice(n, tag, vs) => {
            let var = fir.choices.get(n).and_then(|c| c.variants.iter().find(|x| x.tag == *tag)).ok_or("variant")?;
            let fields = var.fields.iter().zip(vs).map(|((f, _), v)| Ok((f.clone(), to_prop_value(fir, v)?))).collect::<Result<_, String>>()?;
            PropValue::Choice(n.clone(), var.name.clone(), *tag, fields)
        }
        FirVal::Array(vs) => PropValue::Array(vs.iter().map(|v| to_prop_value(fir, v)).collect::<Result<_, _>>()?),
        FirVal::Slice(vs) => PropValue::Slice(vs.iter().map(|v| to_prop_value(fir, v)).collect::<Result<_, _>>()?),
        FirVal::Tuple(_) => return Err("not a law parameter value".into()),
        FirVal::Dec(_) => return Err("`Decimal` is not a law-replay value".into()),
    })
}

/// Counterexample text `name = literal, ..`.
#[must_use]
pub fn model_text(fir: &FirModule, params: &[SmtParam], vals: &[FirVal]) -> String {
    params
        .iter()
        .zip(vals)
        .map(|(p, v)| match (v, to_prop_value(fir, v)) {
            (FirVal::Dec(d), _) => format!("{} = {d}", p.name),
            (_, Ok(pv)) => format!("{} = {}", p.name, sal_prop::format_sal_literal(&pv)),
            (_, Err(_)) => format!("{} = {v:?}", p.name),
        })
        .collect::<Vec<_>>()
        .join(", ")
}

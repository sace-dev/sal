//! Differential encoder check: on concrete inputs, a query's violation formula (evaluated
//! in-process by [`eval_script`]) must hold exactly when the `FIR` reference interpreter
//! reproduces the obligation's failure ([`replay_fir`]). A wrong encoding (Euclidean instead
//! of truncating division, shift counts modulo the width, eager `and`) disagrees on some
//! input. Abstracted queries (havocked loop state, opaque calls) are skipped: their formulas
//! have free constants.

use super::term_eval::{TVal, eval_script, tv_bits};
use super::vc::{SmtQuery, encode_owner};
use super::{Dialect, EncoderBugs, Leaf};
use crate::interp::FirVal;
use crate::replay::replay_fir;
use sal_mir::fir::{FirModule, FirType};
use std::collections::BTreeMap;

// @sace-calls dec_fixed_text
// @sace-calls zero
// @sace-calls seq_elem_ty
/// Ground values of `v`'s leaves (in layout order), integers as `bits`-wide patterns when
/// `bv`, else as integers.
fn diff_leaves(fir: &FirModule, ty: &FirType, v: &FirVal, bv: bool, out: &mut Vec<TVal>) -> Result<(), String> {
    let int = |x: i128, w: sal_core::numeric::IntWidth| if bv { TVal::Bv(tv_bits(x, w.bit_width()), w.bit_width()) } else { TVal::Int(x) };
    match (ty, v) {
        (FirType::Unit, _) => {}
        (FirType::Bool, FirVal::Bool(b)) => out.push(TVal::Bool(*b)),
        (FirType::Int(w), FirVal::Int(x, _)) => out.push(int(*x, *w)),
        (FirType::Decimal, FirVal::Dec(d)) => {
            let fixed = sal_mir::fir::dec_fixed_text(d.mantissa(), d.scale()).and_then(|t| t.parse::<i128>().ok());
            out.push(TVal::Int(fixed.ok_or("a `Decimal` beyond the evaluator's i128")?));
        }
        (FirType::Record(n), FirVal::Rec(_, vs)) => {
            let r = fir.records.get(n).ok_or("record")?;
            for ((_, t), x) in r.fields.iter().zip(vs) {
                diff_leaves(fir, t, x, bv, out)?;
            }
        }
        (FirType::Choice(n), FirVal::Choice(_, tag, vs)) => {
            let c = fir.choices.get(n).ok_or("choice")?;
            out.push(int(i128::from(*tag), sal_core::numeric::IntWidth::Int64));
            for var in &c.variants {
                for (k, (_, t)) in var.fields.iter().enumerate() {
                    let zero = crate::interp::Interp::new(fir).zero(t).map_err(|e| format!("{e:?}"))?;
                    let x = if var.tag == *tag { vs.get(k).unwrap_or(&zero) } else { &zero };
                    diff_leaves(fir, t, x, bv, out)?;
                }
            }
        }
        (FirType::Array(t, _), FirVal::Array(vs)) => {
            for x in vs {
                diff_leaves(fir, t, x, bv, out)?;
            }
        }
        (FirType::Tuple(ts), FirVal::Tuple(vs)) => {
            for (t, x) in ts.iter().zip(vs) {
                diff_leaves(fir, t, x, bv, out)?;
            }
        }
        (FirType::Slice(t), FirVal::Slice(vs)) => {
            out.push(int(i128::try_from(vs.len()).unwrap_or(0), sal_core::numeric::IntWidth::Int64));
            let per: Vec<Vec<TVal>> = vs.iter().map(|x| {
                let mut leaves = Vec::new();
                diff_leaves(fir, t, x, bv, &mut leaves).map(|()| leaves)
            }).collect::<Result<_, _>>()?;
            let n = super::layout(fir, t)?.len();
            for k in 0..n {
                let entries = per.iter().enumerate().filter_map(|(i, l)| Some((i128::try_from(i).ok()?, l.get(k)?.clone()))).collect();
                out.push(TVal::Arr { default: Box::new(TVal::Bool(false)), entries });
            }
        }
        (FirType::List(_) | FirType::Bytes | FirType::String, FirVal::Slice(vs)) => {
            let elem = super::encode_seq::seq_elem_ty(ty).ok_or("sequence element type")?;
            out.extend([int(i128::try_from(vs.len()).unwrap_or(0), sal_core::numeric::IntWidth::Int64), int(0, sal_core::numeric::IntWidth::Int64)]);
            let mut entries = BTreeMap::new();
            for (k, x) in vs.iter().enumerate() {
                let mut leaf = Vec::new();
                diff_leaves(fir, &elem, x, bv, &mut leaf)?;
                entries.insert(i128::try_from(k).unwrap_or(0), leaf.pop().ok_or("sequence element leaf")?);
            }
            let default = if let FirType::Int(w) = elem { int(0, w) } else { TVal::Bool(false) };
            out.push(TVal::Arr { default: Box::new(default), entries });
        }
        _ => return Err(format!("value {v:?} does not have type {ty:?}")),
    }
    Ok(())
}

/// The constant assignment putting `args` into a query's parameter leaves.
fn diff_assign(fir: &FirModule, q: &SmtQuery, args: &[FirVal]) -> Result<BTreeMap<String, TVal>, String> {
    let bv = q.logic == super::SmtLogic::Bv;
    let mut out = BTreeMap::new();
    for (p, v) in q.params.iter().zip(args) {
        let mut vals = Vec::new();
        diff_leaves(fir, &p.ty, v, bv, &mut vals)?;
        if vals.len() != p.leaves.len() {
            return Err("leaf count mismatch".into());
        }
        out.extend(p.leaves.iter().map(|l: &Leaf| l.term.clone()).zip(vals));
    }
    Ok(out)
}

/// One disagreement between an encoding and the reference interpreter.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Mismatch {
    pub obligation: String,
    pub args: Vec<FirVal>,
    /// What the encoding says (`true`: the obligation fails on `args`).
    pub encoded: bool,
}

// @sace-calls encode_owner
// @sace-calls diff_assign
// @sace-calls eval_script
// @sace-calls replay_fir
/// Every disagreement of `owner`'s encoding with the interpreter over `inputs`, and the
/// number of (query, input) pairs compared.
///
/// # Errors
/// The owner cannot be encoded.
pub fn differential_check(fir: &FirModule, owner: &str, d: &dyn Dialect, bugs: EncoderBugs, inputs: &[Vec<FirVal>]) -> Result<(Vec<Mismatch>, usize), String> {
    let queries = encode_owner(fir, owner, d, bugs)?;
    let mut out = Vec::new();
    let mut compared = 0;
    for q in queries.iter().filter(|q| !q.abstracted) {
        let Some(site) = crate::obligation::find_site(fir, owner, q.site) else { continue };
        for args in inputs {
            let Ok(assign) = diff_assign(fir, q, args) else { continue };
            let (Ok(encoded), Some(actual)) = (eval_script(&q.script, &assign), replay_fir(fir, owner, site, args)) else { continue };
            compared += 1;
            if encoded != actual {
                out.push(Mismatch { obligation: q.obligation.clone(), args: args.clone(), encoded });
            }
        }
    }
    Ok((out, compared))
}

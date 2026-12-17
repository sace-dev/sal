//! Verification conditions: one SMT query per obligation site.
//!
//! A function has a context per own `requires` clause (its well-definedness, under the earlier
//! clauses), one for its body (under every `requires`), and one per `ensures` clause (the body
//! assumed to return normally, then the clause); a law has one per `ensures` clause (under its
//! `requires`). A query is the context's declarations and assumptions plus the assertion that
//! the site's goal can fail: `unsat` proves the obligation.

use super::flatten::{Encoder, Goal, smt_and};
use super::{Dialect, EncodeError, EncoderBugs, Leaf, RECURSION_NEEDS_LEAN, SmtLogic};
use sal_mir::fir::{FirBind, FirClause, FirFn, FirLaw, FirModule, FirType, SiteId};
use std::collections::BTreeMap;
use std::fmt::Write as _;

/// One owner parameter and the constants holding its leaves (for model decoding).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtParam {
    pub name: String,
    pub ty: FirType,
    pub leaves: Vec<Leaf>,
}

/// One obligation's SMT query.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SmtQuery {
    /// Obligation id (`<owner>#s<site>`).
    pub obligation: String,
    pub owner: String,
    pub site: SiteId,
    pub logic: SmtLogic,
    /// Declarations and assertions (no `push` / `check-sat`).
    pub script: String,
    pub params: Vec<SmtParam>,
    /// A loop or opaque call was over-approximated: a model may be spurious.
    pub abstracted: bool,
}

// @sace-calls fresh_value
fn vc_params(enc: &mut Encoder<'_>, binds: &[FirBind]) -> Result<Vec<SmtParam>, EncodeError> {
    let mut out = Vec::with_capacity(binds.len());
    for b in binds {
        let leaves = enc.fresh_value("p", &b.ty)?;
        enc.env.insert(b.var, (leaves.clone(), b.ty.clone()));
        out.push(SmtParam { name: b.hint.clone(), ty: b.ty.clone(), leaves });
    }
    Ok(out)
}

/// The values of `params` (for binding a clause's own parameters).
fn vc_values(params: &[SmtParam]) -> Vec<(Vec<Leaf>, FirType)> {
    params.iter().map(|p| (p.leaves.clone(), p.ty.clone())).collect()
}

// @sace-calls assume_clause
/// Asserts that each clause holds (and evaluates without trapping) over `vals`.
fn vc_assume(enc: &mut Encoder<'_>, clauses: &[FirClause], vals: &[(Vec<Leaf>, FirType)]) -> Result<(), EncodeError> {
    for c in clauses {
        let (v, ok) = enc.assume_clause(c, vals.to_vec())?;
        enc.asserts.push(smt_and(&[ok, v]));
    }
    Ok(())
}

// @sace-calls expr
/// Encodes clause `c` over `vals` with goals at its checks, plus its own obligation `site`.
fn vc_clause_goals(enc: &mut Encoder<'_>, c: &FirClause, vals: Vec<(Vec<Leaf>, FirType)>) -> Result<(), EncodeError> {
    for (b, v) in c.params.iter().zip(vals) {
        enc.env.insert(b.var, v);
    }
    enc.goal_mode = true;
    let r = enc.expr(&c.body)?;
    if let Some(site) = c.site {
        let mut path = enc.path.clone();
        path.push(r.ok);
        let cond = r.leaves.first().map(|l| l.term.clone()).ok_or("non-Bool clause")?;
        enc.goals.push(Goal { site, path, cond });
    }
    Ok(())
}

/// The queries of one finished context: one per site, failing if any goal of it fails.
fn vc_queries(enc: &Encoder<'_>, owner: &str, params: &[SmtParam]) -> Vec<SmtQuery> {
    let mut by_site: BTreeMap<SiteId, Vec<&Goal>> = BTreeMap::new();
    for g in &enc.goals {
        by_site.entry(g.site).or_default().push(g);
    }
    let mut head = String::new();
    for d in &enc.decls {
        let _ = writeln!(head, "{d}");
    }
    for a in &enc.asserts {
        let _ = writeln!(head, "(assert {a})");
    }
    by_site
        .into_iter()
        .map(|(site, goals)| {
            let fails: Vec<String> = goals.iter().map(|g| smt_and(&[smt_and(&g.path), format!("(not {})", g.cond)])).collect();
            let violation = if fails.len() == 1 { fails[0].clone() } else { format!("(or {})", fails.join(" ")) };
            SmtQuery {
                obligation: format!("{owner}#s{}", site.0),
                owner: owner.to_string(),
                site,
                logic: enc.d.logic(),
                script: format!("{head}(assert {violation})\n"),
                params: params.to_vec(),
                abstracted: enc.abstracted,
            }
        })
        .collect()
}

// @sace-calls expr
// @sace-calls vc_params
// @sace-calls vc_values
// @sace-calls vc_assume
// @sace-calls vc_clause_goals
// @sace-calls vc_queries
// @sace-calls split
/// Every query of function `f`.
fn vc_function(fir: &FirModule, f: &FirFn, d: &dyn Dialect, bugs: EncoderBugs) -> Result<Vec<SmtQuery>, EncodeError> {
    let binds: Vec<FirBind> = f.params.iter().map(|p| p.bind.clone()).collect();
    let mut out = Vec::new();
    for (i, c) in f.requires.iter().enumerate() {
        let mut enc = Encoder::new(fir, d, bugs);
        let params = vc_params(&mut enc, &binds)?;
        vc_assume(&mut enc, &f.requires[..i], &vc_values(&params))?;
        vc_clause_goals(&mut enc, c, vc_values(&params))?;
        out.extend(vc_queries(&enc, &f.name, &params));
    }
    let mut enc = Encoder::new(fir, d, bugs);
    let params = vc_params(&mut enc, &binds)?;
    vc_assume(&mut enc, &f.requires, &vc_values(&params))?;
    enc.expr(&f.body)?;
    out.extend(vc_queries(&enc, &f.name, &params));
    for c in &f.ensures {
        let mut enc = Encoder::new(fir, d, bugs);
        let params = vc_params(&mut enc, &binds)?;
        let vals = vc_values(&params);
        vc_assume(&mut enc, &f.requires, &vals)?;
        enc.goal_mode = false;
        let body = enc.expr(&f.body)?;
        enc.path.push(body.ok);
        let edits: Vec<FirType> = f.params.iter().filter(|p| p.edit).map(|p| p.bind.ty.clone()).collect();
        let mut tys = vec![f.ret.clone()];
        tys.extend(edits);
        let parts = if tys.len() > 1 { enc.split(body.leaves, &tys)? } else { vec![body.leaves] };
        let mut post_edits = parts.iter().skip(1);
        let mut bound = Vec::new();
        for (p, v) in f.params.iter().zip(&vals) {
            bound.push(if p.edit { (post_edits.next().cloned().ok_or("edit arity")?, p.bind.ty.clone()) } else { v.clone() });
        }
        bound.extend(f.params.iter().zip(&vals).filter(|(p, _)| p.edit).map(|(_, v)| v.clone()));
        if f.ret != FirType::Unit {
            bound.push((parts[0].clone(), f.ret.clone()));
        }
        vc_clause_goals(&mut enc, c, bound)?;
        out.extend(vc_queries(&enc, &f.name, &params));
    }
    Ok(out)
}

/// Every query of `law`.
fn vc_law(fir: &FirModule, law: &FirLaw, d: &dyn Dialect, bugs: EncoderBugs) -> Result<Vec<SmtQuery>, EncodeError> {
    let mut out = Vec::new();
    for c in &law.ensures {
        let mut enc = Encoder::new(fir, d, bugs);
        let params = vc_params(&mut enc, &law.params)?;
        vc_assume(&mut enc, &law.requires, &vc_values(&params))?;
        vc_clause_goals(&mut enc, c, vc_values(&params))?;
        out.extend(vc_queries(&enc, &law.name, &params));
    }
    Ok(out)
}

// @sace-calls vc_function
// @sace-calls vc_law
// @sace-calls fir_owner_recursion
/// Every SMT query of function or law `owner` in dialect `d`.
///
/// # Errors
/// The owner is unknown or uses a construct `d` cannot encode; an owner that reaches a recursive
/// record / choice or a recursive call cycle fails closed with [`RECURSION_NEEDS_LEAN`].
pub fn encode_owner(fir: &FirModule, owner: &str, d: &dyn Dialect, bugs: EncoderBugs) -> Result<Vec<SmtQuery>, EncodeError> {
    if let Some(why) = sal_mir::fir::fir_owner_recursion(fir, owner) {
        return Err(format!("{RECURSION_NEEDS_LEAN}: {why}"));
    }
    if let Some(f) = fir.function(owner) {
        return vc_function(fir, f, d, bugs);
    }
    let law = fir.law(owner).ok_or_else(|| format!("no function or law `{owner}`"))?;
    vc_law(fir, law, d, bugs)
}

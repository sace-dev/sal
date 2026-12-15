//! Counterexample replay: a solver model is only a refutation if running it reproduces the
//! failure. Law models replay on the native law harness ([`CaseExecutor`], the JIT in
//! `sal prove`); every model also replays on the `FIR` reference interpreter, so a model that
//! only exists under loop / callee abstraction (or a broken encoding) is never reported as a
//! counterexample. A replayed trap verifies obligation `owner#s<i>` only when it is that
//! owner's own check (site ids repeat across functions); the JIT harness reports no trap site,
//! so it confirms only `ensures` failures and leaves other law sites to the `FIR` replay.

use crate::interp::{FirVal, Interp, Stop};

/// Version of counterexample replay: part of every proof-cache key (bump it with any change
/// to what a replay verifies; `/2` attributes traps to their owning function).
pub const REPLAY_VERSION: &str = "sal-replay/2";

use crate::prefilter::PrefilterLaw;
use crate::smt::model::to_prop_value;
use sal_mir::fir::{FaultKind, FirClause, FirModule, ObligationSite, SiteKind, SitePart};
use sal_prop::{CaseExecutor, ExecOutcome, encode_words};

/// `Some(true)` when every clause holds on `args`, `Some(false)` when one is false or traps.
fn replay_holds(it: &mut Interp<'_>, owner: &str, clauses: &[FirClause], args: &[FirVal]) -> Option<bool> {
    for c in clauses {
        match it.clause(owner, c, args.to_vec()) {
            Ok(FirVal::Bool(true)) => {}
            Ok(_) | Err(Stop::Trap { .. }) => return Some(false),
            Err(_) => return None,
        }
    }
    Some(true)
}

/// `true` when `stop` is a trap at exactly `site` of `owner` with the site's fault.
fn replay_is_site(stop: &Stop, owner: &str, site: &ObligationSite) -> bool {
    matches!(stop, Stop::Trap { owner: o, site: s, fault } if o == owner && *s == site.id && *fault == FaultKind::of_site(site.kind))
}

// @sace-calls replay_is_site
/// Whether evaluating clause `c` of `owner` on `args` fails at `site` (false result, or a
/// trap at that very site of `owner`).
fn replay_clause_fails(it: &mut Interp<'_>, owner: &str, c: &FirClause, args: Vec<FirVal>, site: &ObligationSite) -> Option<bool> {
    match it.clause(owner, c, args) {
        Ok(FirVal::Bool(false)) => Some(site.kind == SiteKind::Ensures),
        Ok(_) => Some(false),
        Err(stop @ Stop::Trap { .. }) => Some(site.kind != SiteKind::Ensures && replay_is_site(&stop, owner, site)),
        Err(_) => None,
    }
}

// @sace-calls replay_holds
// @sace-calls replay_clause_fails
// @sace-calls replay_is_site
// @sace-calls call
/// Whether `args` reproduce a failure of `site` of `owner` on the `FIR` reference interpreter
/// (`None`: the interpreter cannot run it).
#[must_use]
pub fn replay_fir(fir: &FirModule, owner: &str, site: &ObligationSite, args: &[FirVal]) -> Option<bool> {
    let mut it = Interp::new(fir);
    if let Some(law) = fir.law(owner) {
        if !replay_holds(&mut it, owner, &law.requires, args)? {
            return Some(false);
        }
        let SitePart::Ensures(j) = site.part else { return Some(false) };
        let c = law.ensures.iter().find(|c| c.index == j)?;
        return replay_clause_fails(&mut it, owner, c, args.to_vec(), site);
    }
    let f = fir.function(owner)?;
    match site.part {
        SitePart::Requires(i) => {
            let idx = usize::try_from(i).ok()?;
            if !replay_holds(&mut it, owner, f.requires.get(..idx)?, args)? {
                return Some(false);
            }
            replay_clause_fails(&mut it, owner, f.requires.get(idx)?, args.to_vec(), site)
        }
        SitePart::Body => {
            if !replay_holds(&mut it, owner, &f.requires, args)? {
                return Some(false);
            }
            match it.call(owner, args.to_vec()) {
                Err(stop @ Stop::Trap { .. }) => Some(replay_is_site(&stop, owner, site)),
                Ok(_) => Some(false),
                Err(_) => None,
            }
        }
        SitePart::Ensures(j) => {
            if !replay_holds(&mut it, owner, &f.requires, args)? {
                return Some(false);
            }
            let out = match it.call(owner, args.to_vec()) {
                Ok(v) => v,
                Err(Stop::Trap { .. }) => return Some(false),
                Err(_) => return None,
            };
            let has_edits = f.params.iter().any(|p| p.edit);
            let parts = match (&out, has_edits) {
                (FirVal::Tuple(vs), true) => vs.clone(),
                (v, _) => vec![v.clone()],
            };
            let mut edits = parts.iter().skip(1);
            let mut bound: Vec<FirVal> = f.params.iter().zip(args).map(|(p, a)| if p.edit { edits.next().cloned().unwrap_or(FirVal::Unit) } else { a.clone() }).collect();
            bound.extend(f.params.iter().zip(args).filter(|(p, _)| p.edit).map(|(_, a)| a.clone()));
            if f.ret != sal_mir::fir::FirType::Unit {
                bound.push(parts.first()?.clone());
            }
            let c = f.ensures.iter().find(|c| c.index == j)?;
            replay_clause_fails(&mut it, owner, c, bound, site)
        }
    }
}

// @sace-calls to_prop_value
// @sace-calls encode_words
/// Whether `args` make the native law harness of `law` fail like `site` (`None`: not
/// replayable: no harness, a harness error, or a case past the per-case budget). The harness reports a failing `ensures` clause exactly, but
/// a trap only by fault kind (it may come from a callee), so a matching trap is `None`: the
/// `FIR` replay must attribute it.
pub fn replay_jit(exec: &mut dyn CaseExecutor, fir: &FirModule, law: &PrefilterLaw, site: &ObligationSite, args: &[FirVal]) -> Option<bool> {
    let values = args.iter().map(|v| to_prop_value(fir, v)).collect::<Result<Vec<_>, _>>().ok()?;
    let shapes: Vec<_> = law.params.iter().map(|(_, s)| s.clone()).collect();
    let words = encode_words(&shapes, &values);
    Some(match exec.run_law(&law.name, &words) {
        ExecOutcome::Fail { trap_code: Some(code), site_id } => match (site.kind, site.part) {
            (SiteKind::Ensures, SitePart::Ensures(j)) => site_id == Some(j) && code == FaultKind::Contract.trap_code(),
            _ if code == FaultKind::of_site(site.kind).trap_code() => return None,
            _ => false,
        },
        ExecOutcome::BudgetExceeded | ExecOutcome::HarnessError(_) => return None,
        ExecOutcome::Pass | ExecOutcome::Discard | ExecOutcome::Fail { trap_code: None, .. } => false,
    })
}

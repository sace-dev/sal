//! Actionable SAL hints for `UNKNOWN` verdicts: why a site stayed open, in SAL terms.
//!
//! [`classify_unknown`] reads the obligation (its site kind and clause), the engine's reason and
//! the owner's `FIR` (loops, quantifiers); [`annotate_report`] attaches the SAL location of every
//! located obligation and the hint of every open one to a [`ProveReport`] as a [`SiteNote`].

use crate::obligation::{Obligation, ObligationVerdict, OwnerKind};
use crate::report::{ProveReport, SiteNote};
use sal_mir::fir::{FirExpr, FirModule, SiteKind};

/// Hint for a site under a loop or quantifier.
pub const HINT_LEAN: &str = "loop invariants and quantifiers require Lean; re-run with `sal prove --lean`";

/// Hint for a solver timeout.
pub const HINT_TIMEOUT: &str = "SMT solver timed out; try `--timeout-ms <ms>` or split into smaller helpers with `ensures` contracts";

/// Hint for an open postcondition or arithmetic overflow check.
pub const HINT_BOUNDS: &str = "check whether `requires` input bounds are needed (unbounded/wrapping arithmetic can break postconditions)";

/// Hint when only Tier 0 ran (`--solver rust`, or no SMT solver installed).
pub const HINT_TIER0: &str = "Tier 0 intervals could not prove this site; re-run with `--solver auto` (Z3/Bitwuzla) or `--lean`";

/// Hint for a construct the SMT encoders cannot express.
pub const HINT_ENCODING: &str = "this construct is not SMT-encodable yet; re-run with `sal prove --lean`";

/// Hint for any other open site.
pub const HINT_OTHER: &str = "add `requires` bounds or helper `ensures` contracts, or re-run with `sal prove --lean`";

/// Why SMT declined an obligation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnknownCause {
    Timeout,
    LoopOrQuantifier,
    Tier0Only,
    Encoding,
    Bounds,
    Other,
}

impl UnknownCause {
    /// The actionable SAL hint of this cause.
    #[must_use]
    pub const fn hint(self) -> &'static str {
        match self {
            Self::Timeout => HINT_TIMEOUT,
            Self::LoopOrQuantifier => HINT_LEAN,
            Self::Tier0Only => HINT_TIER0,
            Self::Encoding => HINT_ENCODING,
            Self::Bounds => HINT_BOUNDS,
            Self::Other => HINT_OTHER,
        }
    }
}

/// `true` when `e` contains a loop or a quantifier.
fn hint_iterates(e: &FirExpr) -> bool {
    if matches!(e, FirExpr::While { .. } | FirExpr::ForRange { .. } | FirExpr::Forall { .. } | FirExpr::Exists { .. }) {
        return true;
    }
    let mut found = false;
    e.for_each_child(&mut |c| found = found || hint_iterates(c));
    found
}

// @sace-calls hint_iterates
/// `true` when the owner of `o` has a loop or quantifier in its body or clauses.
fn hint_owner_iterates(fir: &FirModule, o: &Obligation) -> bool {
    match o.kind {
        OwnerKind::Function => fir.function(&o.owner).is_some_and(|f| {
            std::iter::once(&f.body).chain(f.requires.iter().chain(&f.ensures).map(|c| &c.body)).any(hint_iterates)
        }),
        OwnerKind::Law => fir.law(&o.owner).is_some_and(|l| l.requires.iter().chain(&l.ensures).any(|c| hint_iterates(&c.body))),
    }
}

// @sace-calls hint_owner_iterates
/// Why obligation `o` (of `fir`) stayed `UNKNOWN` with reason `why`; `smt_ran` is `false` when
/// only Tier 0 (and the pre-filter) ran.
#[must_use]
pub fn classify_unknown(fir: &FirModule, o: &Obligation, why: &str, smt_ran: bool) -> UnknownCause {
    let why = why.to_ascii_lowercase();
    if why.contains("timeout") || why.contains("timed out") || why.contains("deadline") {
        return UnknownCause::Timeout;
    }
    if why.contains("loop") || why.contains("quantif") || hint_owner_iterates(fir, o) {
        return UnknownCause::LoopOrQuantifier;
    }
    if !smt_ran {
        return UnknownCause::Tier0Only;
    }
    if why.contains("not smt-encodable") || why.contains("no smt goal") {
        return UnknownCause::Encoding;
    }
    match o.site.kind {
        SiteKind::Ensures
        | SiteKind::AddOverflow
        | SiteKind::SubOverflow
        | SiteKind::MulOverflow
        | SiteKind::NegOverflow
        | SiteKind::CastOverflow
        | SiteKind::Overflow
        | SiteKind::DivOverflow
        | SiteKind::RemOverflow => UnknownCause::Bounds,
        _ => UnknownCause::Other,
    }
}

// @sace-calls classify_unknown
// @sace-calls hint
/// Notes the SAL location (from each site's span) of every obligation of `report` and the hint
/// of every `UNKNOWN` one (see [`classify_unknown`]).
pub fn annotate_report(fir: &FirModule, smt_ran: bool, report: &mut ProveReport) {
    for r in &report.results {
        let hint = match &r.verdict {
            ObligationVerdict::Unknown(why) => Some(classify_unknown(fir, &r.obligation, why, smt_ran).hint().to_string()),
            _ => None,
        };
        let span = r.obligation.site.span;
        if span.is_none() && hint.is_none() {
            continue;
        }
        let (line, col) = span.map_or((0, 0), |s| (s.line, s.col));
        report.site_notes.insert(r.obligation.id(), SiteNote { file: None, line, col, snippet: None, hint });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sal_mir::fir::{ObligationSite, SiteId, SitePart};

    fn ob(kind: SiteKind, part: SitePart) -> Obligation {
        let site = ObligationSite { id: SiteId(0), kind, part, callee: None, span: Some(sal_core::ast::Span::new(4, 3)) };
        Obligation { owner: "f".into(), kind: OwnerKind::Function, site }
    }

    #[test]
    fn causes_follow_reason_site_and_mode() {
        let fir = FirModule::default();
        let add = ob(SiteKind::AddOverflow, SitePart::Body);
        assert_eq!(classify_unknown(&fir, &add, "solver timed out after 10 ms", true), UnknownCause::Timeout);
        assert_eq!(classify_unknown(&fir, &add, "spurious model under loop/callee abstraction: x = 1", true), UnknownCause::LoopOrQuantifier);
        assert_eq!(classify_unknown(&fir, &add, "not proved by tier0 (no SMT solver run)", false), UnknownCause::Tier0Only);
        assert_eq!(classify_unknown(&fir, &add, "solver answered unknown", true), UnknownCause::Bounds);
        assert_eq!(classify_unknown(&fir, &ob(SiteKind::Ensures, SitePart::Ensures(0)), "solver answered unknown", true).hint(), HINT_BOUNDS);
        assert_eq!(classify_unknown(&fir, &ob(SiteKind::SliceBounds, SitePart::Body), "solver answered unknown", true), UnknownCause::Other);
        assert_eq!(classify_unknown(&fir, &add, "not SMT-encodable: floats", true).hint(), HINT_ENCODING);
    }
}

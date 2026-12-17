//! Wave 4C · proved integer narrowing: `Int64` / `UInt64` locals, `for` counters and private
//! record fields re-typed to `Int32` / `UInt32` (fields down to 16 or 8 bits) wherever every
//! value they can hold provably fits.
//!
//! The pass is a fail-closed, bounded-depth `SAL-MIR` → `SAL-MIR` rewrite for release, size and
//! `--proofs` builds only ([`super::ThinProfile`]); `sal check`, `sal run` and plain dev builds
//! never reach it. Its steps:
//!
//! 1. [`decls`] picks the keys it may touch and gathers every write to them ([`writes`]);
//! 2. [`facts`] solves their exact `WideInt` ranges ([`iv`]) with a bounded number of rounds,
//!    using the leading `requires` checks as parameter bounds;
//! 3. [`shape`] picks each key's width: the smallest allowed one every write computes in with
//!    exactly its old traps;
//! 4. [`rewrite`] applies the plan to a scratch copy, which must pass [`verify_mir_at`] (and the
//!    shared record layout must re-run) before the very same plan is applied in place.
//!
//! The rewrite runs *after* [`crate::elide::link_proved`]: it never rebuilds a node, and the
//! [`NarrowReport::moved`] / [`NarrowReport::proved`] it returns let [`carry_proved`] keep every
//! certified [`ProvedNodes`] entry on its node and register the checks the narrowing proved
//! itself: the range proof that lets a node narrow is exactly the proof that it cannot trap in
//! its new width (a sound `WideInt` interval, like the backends' own range-based elision). Exported
//! signatures, extern and runtime boundaries, choice payloads and boxed or container records
//! keep their layout and 64-bit values; a narrowed value read where its old type is expected is
//! widened back first, so every observable value is unchanged.

mod decls;
mod facts;
mod iv;
mod rewrite;
mod shape;
mod writes;

use crate::elide::ProvedNodes;
use crate::facts::FactTrust;
use crate::fir::SiteKind;
use crate::mir::{MirError, MirModule, MirType, MirVerifyStage, SiteNode, relayout, verify_mir_at};
use decls::Key;
use shape::{MinBits, Plan, Shaper};
use std::collections::BTreeMap;

/// Narrowing knobs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct NarrowConfig {
    /// Smallest width a local or `for` counter narrows to (32: the native `i32` of every target).
    pub local_bits: u32,
    /// Smallest width a private record field narrows to (8, 16 or 32).
    pub field_bits: u32,
    /// Stage the narrowed module must still verify at.
    pub stage: MirVerifyStage,
}

impl Default for NarrowConfig {
    fn default() -> Self {
        Self { local_bits: 32, field_bits: 8, stage: MirVerifyStage::NativeOwned }
    }
}

/// What [`narrow_integers`] did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct NarrowReport {
    /// `"<fn>: <local> Int64 -> Int32"` per narrowed local or `for` counter.
    pub locals: Vec<String>,
    /// `"<record>.<field> Int64 -> Int8"` per narrowed record field.
    pub fields: Vec<String>,
    /// Why nothing (or less) was narrowed.
    pub notes: Vec<String>,
    /// `(old, new)` address of every node a conversion wrapper moved.
    pub moved: Vec<(SiteNode, SiteNode)>,
    /// Every check the narrowing proves impossible: each inserted narrowing conversion (its
    /// operand provably fits) and each re-typed operator (its exact range fits its new width).
    pub proved: Vec<(SiteNode, SiteKind)>,
}

impl NarrowReport {
    /// `true` when nothing was narrowed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.locals.is_empty() && self.fields.is_empty()
    }
}

/// Moves and proofs of one in-place application.
type Links = (Vec<(SiteNode, SiteNode)>, Vec<(SiteNode, SiteKind)>);

// @sace-calls stmts
// @sace-calls requires_prefix
/// Applies `plan` to every function of `m`, then re-lays out its records when a field narrowed.
fn apply(m: &mut MirModule, plan: &Plan, facts: &facts::Facts, types: &[decls::LocalTypes], rec_fields: &BTreeMap<String, BTreeMap<String, MirType>>) -> Result<Links, MirError> {
    let mut links = Links::default();
    for (fi, f) in m.functions.iter_mut().enumerate() {
        let Some(types) = types.get(fi) else { continue };
        let mut rw = rewrite::Rewriter { fi, plan, shaper: Shaper { facts, free: Some(plan) }, types, rec_fields, moved: Vec::new(), proved: Vec::new() };
        // The leading `requires` prefix runs before the parameter bounds hold: never rewritten
        // (it writes no tracked key and mentions no narrowed record, see `facts::requires_prefix`).
        let skip = facts::requires_prefix(&f.body);
        rw.stmts(f.body.get_mut(skip..).unwrap_or_default());
        links.0.append(&mut rw.moved);
        links.1.append(&mut rw.proved);
    }
    let mut fields = false;
    for (k, n) in &plan.keys {
        if let Key::Field(r, f) = k
            && let Some(field) = m.records.get_mut(r).and_then(|rec| rec.fields.iter_mut().find(|x| &x.name == f))
        {
            field.ty = MirType::Int(*n);
            fields = true;
        }
    }
    if fields {
        relayout(m)?;
    }
    Ok(links)
}

// @sace-calls collect
// @sace-calls solve
// @sace-calls choose
// @sace-calls apply
// @sace-calls verify_mir_at
/// Narrows the integer locals, `for` counters and private record fields of `module` in place
/// (see the module docs). Never narrows anything it cannot prove; a module the rewrite would
/// leave unverifiable is left untouched. Pass the result to [`carry_proved`].
///
/// # Errors
///
/// Returns [`MirError`] only if re-laying out the module fails after the scratch copy passed.
pub fn narrow_integers(module: &mut MirModule, cfg: &NarrowConfig) -> Result<NarrowReport, MirError> {
    let mut report = NarrowReport::default();
    let d = decls::collect(module);
    if d.widths.is_empty() {
        return Ok(report);
    }
    let Some(facts) = facts::solve(&module.functions, &d) else {
        report.notes.push("integer ranges did not settle within the round bound; nothing narrowed".to_string());
        return Ok(report);
    };
    let plan = shape::choose(&d, &facts, MinBits { local: cfg.local_bits, field: cfg.field_bits });
    let (types, rec_fields) = (d.local_types, d.rec_fields);
    if plan.keys.is_empty() {
        return Ok(report);
    }
    let mut scratch = module.clone();
    if let Err(e) = apply(&mut scratch, &plan, &facts, &types, &rec_fields).and_then(|_| verify_mir_at(&scratch, cfg.stage)) {
        report.notes.push(format!("narrowed module did not verify, nothing narrowed: {e}"));
        return Ok(report);
    }
    drop(scratch);
    (report.moved, report.proved) = apply(module, &plan, &facts, &types, &rec_fields)?;
    for (k, n) in &plan.keys {
        let from = facts.widths.get(k).map_or_else(String::new, |w| format!("{w:?}"));
        match k {
            Key::Local(fi, x) => {
                let f = module.functions.get(*fi).map_or("?", |f| f.name.as_str());
                report.locals.push(format!("{f}: {x} {from} -> {n:?}"));
            }
            Key::Field(r, f) => report.fields.push(format!("{r}.{f} {from} -> {n:?}")),
        }
    }
    Ok(report)
}

/// Moves the certified facts of every node [`narrow_integers`] moved to its new address (the old
/// slot now holds the wrapper, which keeps none of them), and registers every narrowing
/// conversion it proved as check-free, in a backend's `nodes`.
pub fn carry_proved(nodes: &mut ProvedNodes, report: &NarrowReport) {
    let moved: BTreeMap<SiteNode, SiteNode> = report.moved.iter().copied().collect();
    let carried: Vec<((SiteNode, SiteKind), FactTrust)> = nodes.iter().filter_map(|((n, k), t)| moved.get(n).map(|to| ((*to, *k), *t))).collect();
    nodes.retain(|(n, _), _| !moved.contains_key(n));
    nodes.extend(carried);
    for key in &report.proved {
        nodes.entry(*key).or_insert(FactTrust::Certified);
    }
}

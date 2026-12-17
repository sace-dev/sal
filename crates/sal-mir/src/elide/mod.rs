//! The one shared proof seam of every backend: certified contract elision, body-check
//! certificates, `f$proved` clones, and proved-total functions, driven by [`ProvedFacts`]
//! (`sal prove --emit-facts`).
//!
//! Elision rewrites the checked module before `SAL-MIR` lowering, so no backend ever emits a
//! dropped clause's `TRAP_CONTRACT` branch. It is fail-closed:
//!
//! * the facts of a function count only when the `FIR` hash recomputed from the module being
//!   compiled, resolved for the build's [`TargetId`], equals the recorded one (any edit to the
//!   function or a transitive callee makes its facts stale; a `target(...)` override body is
//!   matched under its own target-resolved spec name);
//! * `ensures` clause `i` of `f` is dropped only when every site of the clause (its own
//!   well-definedness and its truth) is proved;
//! * `requires` clause `i` of `f` is dropped only for an internal function (not an export,
//!   so `--entry` must be given; exports are resolved by the backend's own
//!   [`crate::mir::EntryExports`], so a mangled `sal_ns_...` entry spelling exports too), when every
//!   function of the module lowered to `FIR` with current facts and every call site's
//!   `requires i of f` site, plus the clause's own well-definedness, is proved;
//! * only `Certified` facts (Lean kernel, Tier 0) are used unless `allow_smt`
//!   (`--elide=smt`) also admits `SmtChecked` ones. Generic functions are never touched.
//!
//! [`elide_proved_for_target`] also returns the certified *body* sites of every current,
//! non-generic function left with no runtime `ensures`, and the functions whose `requires` still
//! checked at runtime may be skipped per call site (see [`body`]). A backend then lowers
//! [`Elided::module`] to its own executable `SAL-MIR` and calls [`link_proved`], which matches
//! the certificates against exactly that MIR and returns a [`ProofLink`]: the certified nodes
//! ([`ProvedNodes`]) and the proved-total functions ([`ProofLink::is_total`], see [`total`]).

mod body;
mod contracts;
mod total;

pub use body::{BodyCert, CloneLowering, PlainLowering, ProvedNodes, clone_name, link_proved};
#[doc(hidden)]
pub use body::certified_nodes_for_test;
pub use contracts::elide_proved_for_target;

use crate::facts::ProvedFacts;
use crate::mir::{MirExpr, MirModule, MirStmt, SiteKind, SiteNode};
use crate::opt::ProvedVariant;
use crate::opt::variant_thin::ThinPlan;
use sal_core::TargetId;
use sal_core::ast::Module;
use std::collections::{BTreeMap, BTreeSet};

/// What [`elide_proved_contracts`] did.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ElisionReport {
    /// `"<fn> requires|ensures <i>"` for every dropped clause.
    pub elided: Vec<String>,
    /// Why facts were ignored (stale hashes, missing functions).
    pub notes: Vec<String>,
}

/// What [`elide_proved_for_target`] found: the target-neutral elided module and everything a
/// backend needs to certify the executable `SAL-MIR` it lowers from it.
#[derive(Debug, Clone)]
pub struct Elided {
    /// The module (resolved for the target) with every fully proved clause dropped.
    pub module: Module,
    pub report: ElisionReport,
    /// The body certificate of every function that has one.
    pub certs: BTreeMap<String, BodyCert>,
    /// Functions whose certified call sites may call a `requires`-free clone, with the
    /// `requires` clauses `module` still checks in them.
    pub clones: BTreeMap<String, BTreeSet<u32>>,
    /// `module` with every `requires` of the [`Self::clones`] functions dropped: the bodies of
    /// the clones (`None` when there are none).
    pub unchecked: Option<Module>,
    /// Functions whose facts are current (exact `FIR` hash match).
    pub current: BTreeSet<String>,
    /// Functions declaring any `requires` clause (checked or dropped): their certified body
    /// sites hold only under it, so they are never [`ProofLink::is_total`].
    pub assumes: BTreeSet<String>,
    /// The single variant a certified (never SMT-only) `ensures isOk(result)` /
    /// `isSome(result)` clause of current facts proves each function always returns (see
    /// [`crate::opt::variant_thin`]).
    pub variants: BTreeMap<String, ProvedVariant>,
    /// The variant-thinning plan [`link_proved`] also applies to each `f$proved` clone.
    pub thin: Option<ThinPlan>,
}

/// What [`link_proved`] certified in one backend's executable `SAL-MIR`.
#[derive(Debug, Clone, Default)]
pub struct ProofLink {
    /// Executable-MIR nodes whose runtime check is certified.
    pub nodes: ProvedNodes,
    /// One report line per function with certified body checks (or why none are).
    pub lines: Vec<String>,
    /// Proved-total functions (see [`total`]).
    pub total: BTreeSet<String>,
}

impl ProofLink {
    /// `true` when `fn_name` is proved total: pure, trap-free on every input, terminating, and
    /// calling only proved-total functions (see [`total`]).
    #[must_use]
    pub fn is_total(&self, fn_name: &str) -> bool {
        self.total.contains(fn_name)
    }

    /// `true` when `mir` defines at least one function and every one of them is proved total.
    #[must_use]
    pub fn all_total(&self, mir: &MirModule) -> bool {
        !mir.functions.is_empty() && mir.functions.iter().all(|f| self.is_total(&f.name))
    }
}

/// `true` when `kinds` is non-empty and every one of those checks of expression `e` (a node of
/// the executable `SAL-MIR` passed to [`link_proved`]) is certified in `proved`: the one lookup
/// a backend needs before it prints `e` without its runtime guard.
#[must_use]
pub fn expr_proved(proved: &ProvedNodes, e: &MirExpr, kinds: &[SiteKind]) -> bool {
    let node = SiteNode { addr: std::ptr::from_ref(e).addr(), stmt: false };
    !kinds.is_empty() && kinds.iter().all(|&k| proved.contains_key(&(node, k)))
}

/// `true` when the `kind` check of statement `s` (`ArraySet` / `TrapIf`) is certified in `proved`.
#[must_use]
pub fn stmt_proved(proved: &ProvedNodes, s: &MirStmt, kind: SiteKind) -> bool {
    proved.contains_key(&(SiteNode { addr: std::ptr::from_ref(s).addr(), stmt: true }, kind))
}

// @sace-calls elide_proved_contracts_for_target
/// `module` with every contract clause `facts` prove dropped, for the native target (see the
/// module docs). `entries` are the exported roots (`None`: every function is exported).
#[must_use]
pub fn elide_proved_contracts(module: &Module, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> (Module, ElisionReport) {
    elide_proved_contracts_for_target(module, TargetId::Native, facts, entries, allow_smt)
}

// @sace-calls elide_proved_for_target
/// [`elide_proved_contracts`] for `target`: facts are matched against `module` resolved for
/// `target`, so a `target(...)` override body verifies its own exact `FIR` hash.
#[must_use]
pub fn elide_proved_contracts_for_target(module: &Module, target: TargetId, facts: &ProvedFacts, entries: Option<&[&str]>, allow_smt: bool) -> (Module, ElisionReport) {
    let el = elide_proved_for_target(module, target, facts, entries, allow_smt);
    (el.module, el.report)
}

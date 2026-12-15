//! `sal-prop`: deterministic property testing for SAL `law` declarations.
//!
//! A `law name(params) requires .. let .. ensures .. end` is checked against *generated*
//! parameter values through any [`CaseExecutor`] (the Cranelift JIT in `sal test`, a mock in
//! unit tests, a solver's model replay later):
//!
//! * **exhaustive** when the whole parameter domain has at most `exhaustive_limit` values
//!   (reported as [`LawStatus::Exhausted`]: every input was checked);
//! * otherwise **boundary-biased random**: an all-zero case, boundary combinations (`0`, `±1`,
//!   `MIN`, `MAX`, powers of two, `2^k - 1` masks), then seeded [`SplitMix64`] draws;
//! * a failure is **shrunk** field by field to a minimal counterexample that still fails with
//!   the same trap code and site, and printed as SAL literals ([`format_sal_literal`]).
//!
//! Every case is a [`ChoiceTape`] of raw draws, so runs are reproducible from one seed (by
//! default derived from the law name and parameter types) and failing tapes can be persisted
//! in `.sal-cache/regressions/` ([`RegressionStore`]) and replayed first.
//!
//! This crate depends only on `sal-core` and `sal-mir` (for [`PropShape`]): it never links a
//! backend or SACE.

#![forbid(unsafe_code)]

#[path = "gen.rs"]
pub mod generate;

pub mod regressions;
pub mod rng;
pub mod runner;
pub mod shrink;
pub mod value;

pub use generate::{GenMode, decode_tape, default_seed, domain_size, nth_values, param_signature, values_to_tape};
pub use regressions::RegressionStore;
pub use rng::{ChoiceTape, SplitMix64};
pub use runner::{Counterexample, LawReport, LawStatus, PrefilterOutcome, PropConfig, gave_up, run_extra_cases, run_law, run_laws, run_prefilter};
pub use sal_mir::mir::prop_shape::{PropShape, PropVariant};
pub use shrink::{ShrinkResult, shrink_failure};
pub use value::{PropValue, decode_words, encode_words, format_sal_literal};

/// Result of running a law on one input.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExecOutcome {
    /// Every `ensures` clause held.
    Pass,
    /// A `requires` clause was false: the input is outside the law's domain (skipped sample).
    Discard,
    /// An `ensures` clause was false, or evaluating the law trapped.
    Fail {
        /// `TRAP_*` code (`TRAP_CONTRACT` for a false `ensures`), when known.
        trap_code: Option<u8>,
        /// Fault site: the failing `ensures` clause index, when known.
        site_id: Option<u32>,
    },
    /// The case exhausted the executor's per-case budget (loop iterations): it neither passed
    /// nor failed, so it never refutes, replays or shrinks anything.
    BudgetExceeded,
    /// The executor could not run the case at all (no harness, a native error): never a
    /// counterexample; the run stops and reports the error.
    HarnessError(String),
}

impl ExecOutcome {
    #[must_use]
    pub const fn is_fail(&self) -> bool {
        matches!(self, Self::Fail { .. })
    }
}

/// Runs one law on one flattened input (see [`encode_words`] for the word layout).
pub trait CaseExecutor {
    fn run_law(&mut self, law_name: &str, words: &[i64]) -> ExecOutcome;
}

/// A law to property-test: its qualified name and typed parameters, in order.
#[derive(Debug, Clone, Copy)]
pub struct PropLaw<'a> {
    pub name: &'a str,
    pub params: &'a [(String, PropShape)],
}

impl PropLaw<'_> {
    /// The parameter shapes, in order.
    #[must_use]
    pub fn shapes(&self) -> Vec<PropShape> {
        self.params.iter().map(|(_, s)| s.clone()).collect()
    }
}

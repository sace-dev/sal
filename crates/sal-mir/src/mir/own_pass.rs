//! `SAL 1.1.4` direct-ownership pass (Track B, `docs/design/SAL_1_1_4_OWNERSHIP.md` §2.1).
//!
//! [`apply_direct_ownership`] runs on verified MIR in native pipelines only, so source emitters
//! never see its symbols. It tracks the [`OwnState`] of every `List` / `Map` / `Set` / `Queue`
//! local with the [`super::own_state`] transfer functions only, and rewrites a container `Runtime`
//! call to its [`DIRECT_RT_SYMBOLS`] twin only when the receiver is provably `Exclusive`:
//! a mutation needs [`MutAction::InPlaceReuse`]; a drop needs [`DropAction::DirectFree`] and a
//! handle that no other local of the function may hold.
//!
//! Everything else keeps the copy-on-write / dec-ref symbol (fail closed): `Shared`,
//! `MaybeNull` and `Borrowed` handles (parameters, call results, maybe-moved or dropped locals),
//! handles after a no-op-capable mutation, branch joins that disagree, loop-carried aliasing (loop heads
//! iterate to a fixpoint), call arguments, stored or returned handles, and multi-word
//! (`InlineWords`) slots. A handle copy without a runtime `rc` bump (`let ys = xs`, a field,
//! a call result, a container slot) is over-approximated by per-function alias groups: any
//! event that may copy one handle degrades every local of its group to at least `Shared`.
//! R2's last-use clone elision is not performed (a clone always stays a copy).
//!
//! [`OwnState`]: super::own_state::OwnState
//! [`MutAction::InPlaceReuse`]: super::own_state::MutAction::InPlaceReuse
//! [`DropAction::DirectFree`]: super::own_state::DropAction::DirectFree

use sal_core::builtins::{ContainerFamily, HandleRole, lookup_builtin_by_rt};
use super::{MirError, MirFunction, MirModule, MirType};

mod links;
mod release;
mod walk;

pub use release::{RELEASE_SYMBOL, insert_scope_releases};

use super::container_layout::{SlotStorage, elem_slot_layout};
use std::collections::BTreeMap;
use sal_core::ast::ParamMode;

/// Every copy-on-write / dec-ref container symbol and its `rc == 1` twin (design §3 table),
/// derived from the `direct_symbol` column of `BUILTIN_SPECS` (the length pins the locked design).
pub const DIRECT_RT_SYMBOLS: [(&str, &str); 12] = sal_core::builtins::DIRECT_RT_PAIRS;

/// Copy-on-write mutations that always isolate a shared (`rc > 1`) buffer of a live handle, so
/// a live `Shared` receiver is `Exclusive` afterwards ([`HandleRole::SplitMutate`]). Every other
/// mutation can be a no-op that keeps `rc > 1` (duplicate `set_insert`, absent `set_remove` /
/// `map_remove`, out-of-bounds `list_set`, empty `queue_pop`), and none allocates for a null handle.
// @sace-calls splitting_mutations
pub const SPLITTING_MUTATIONS: [&str; 3] = splitting_mutations();

const fn splitting_mutations() -> [&'static str; 3] {
    let pairs = sal_core::builtins::SPLITTING_RT_PAIRS;
    let mut out = [""; 3];
    let mut i = 0;
    while i < out.len() {
        out[i] = pairs[i].0;
        i += 1;
    }
    out
}

/// The `*_unique` / `*_drop_direct` twin of a copy-on-write / dec-ref container symbol.
#[must_use]
pub fn direct_twin(symbol: &str) -> Option<&'static str> {
    lookup_builtin_by_rt(symbol).filter(|spec| spec.rt_symbol == symbol).and_then(|spec| spec.direct_symbol)
}

/// The copy-on-write / dec-ref twin of a `*_unique` / `*_drop_direct` symbol.
#[must_use]
pub fn cow_twin(symbol: &str) -> Option<&'static str> {
    lookup_builtin_by_rt(symbol).filter(|spec| spec.direct_symbol == Some(symbol)).map(|spec| spec.rt_symbol)
}

/// Rewrite counts of one [`apply_direct_ownership`] run.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct OwnPassStats {
    /// Mutations lowered to a `*_unique` entry point.
    pub in_place: usize,
    /// Drops lowered to a `*_drop_direct` entry point.
    pub direct_frees: usize,
    /// Mutations / drops of a tracked local kept on the copy-on-write / dec-ref symbol.
    pub kept_cow: usize,
}

// @sace-calls fn_has_cow_op
// @sace-calls run_function
/// Rewrite provably exclusive container mutations / drops of every function to their direct
/// twins. Run it after `verify_mir` (which only accepts `BUILTIN_SPECS` symbols), in native
/// pipelines only. Idempotent: a second run changes nothing. On error the module is unchanged.
///
/// # Errors
/// [`MirError::Verify`] when a container is mutated after being moved out on every path, or when
/// a loop head fails to converge (never expected: the lattice is finite and heads only grow).
pub fn apply_direct_ownership(module: &mut MirModule) -> Result<OwnPassStats, MirError> {
    let flags = sal_core::parallel::par_map(&module.functions, 64, walk::fn_has_cow_op);
    if !flags.iter().any(|&has| has) {
        return Ok(OwnPassStats::default());
    }
    let callee_modes: BTreeMap<&str, Vec<ParamMode>> = module
        .functions
        .iter()
        .map(|f| (f.name.as_str(), &f.params))
        .chain(module.externs.iter().map(|x| (x.name.as_str(), &x.params)))
        .filter(|(_, ps)| ps.iter().any(|p| p.mode == ParamMode::Take))
        .map(|(name, ps)| (name, ps.iter().map(|p| p.mode).collect()))
        .collect();
    let mut active: Vec<(usize, MirFunction)> = module
        .functions
        .iter()
        .enumerate()
        .zip(flags)
        .filter(|&(_, has)| has)
        .map(|((i, f), _)| (i, f.clone()))
        .collect();
    let results = sal_core::parallel::par_map_mut(&mut active, 32, |(_, func)| {
        walk::run_function(module, &callee_modes, func)
    });
    let mut stats = OwnPassStats::default();
    for res in results {
        let one = res?;
        stats.in_place += one.in_place;
        stats.direct_frees += one.direct_frees;
        stats.kept_cow += one.kept_cow;
    }
    for (idx, func) in active {
        if let Some(slot) = module.functions.get_mut(idx) {
            *slot = func;
        }
    }
    Ok(stats)
}

/// How a container runtime symbol uses its receiver (argument 0).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Op {
    /// `*_new`: a fresh `rc == 1` handle (R1).
    Fresh,
    /// `*_clone`: `rc += 1` (R2).
    Copy,
    /// A mutation with a `*_unique` twin (R7).
    Mutate,
    /// `*_drop` (R8).
    Drop,
    /// Read-only, never aliases (R5).
    Read,
    /// Any other handle-taking symbol (R9: join `Shared`).
    Other,
}

// @sace-calls lookup_builtin_by_rt
/// Classify a `sal_rt_{list,map,set,queue}_*` symbol or its direct twin by its `BUILTIN_SPECS`
/// handle role (`None` for every other symbol).
fn classify(symbol: &str) -> Option<Op> {
    let spec = lookup_builtin_by_rt(symbol)?;
    if !spec.container.is_some_and(|op| op.family.is_cow()) {
        return None;
    }
    Some(match spec.handle {
        HandleRole::Fresh => Op::Fresh,
        HandleRole::Clone => Op::Copy,
        HandleRole::Drop => Op::Drop,
        HandleRole::Mutate | HandleRole::SplitMutate if spec.direct_symbol.is_some() => Op::Mutate,
        HandleRole::Read | HandleRole::BorrowedRead => Op::Read,
        HandleRole::None | HandleRole::Mutate | HandleRole::SplitMutate => Op::Other,
    })
}

/// A `List` / `Map` / `Set` / `Queue` handle whose state the pass tracks.
fn tracked(ty: &MirType) -> bool {
    matches!(ty, MirType::Container(family, _) if ContainerFamily::from_name(family).is_some_and(ContainerFamily::is_cow))
}

/// A value of `ty` may hold (or view) a container handle.
const fn may_hold(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::Container(..) | MirType::Handle | MirType::Own(_) | MirType::Record(_) | MirType::Choice(_)
            | MirType::Array(..) | MirType::Slice(_)
    )
}

// @sace-calls elem_slot_layout
/// Every slot of container type `ty` is one word (multi-word `InlineWords` ops are never rewritten).
fn word_slots(module: &MirModule, ty: &MirType) -> bool {
    let MirType::Container(_, args) = ty else { return false };
    args.iter().all(|arg| elem_slot_layout(module, arg).is_ok_and(|l| l.storage == SlotStorage::Word64))
}

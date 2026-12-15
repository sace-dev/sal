//! Direct-ownership & uniqueness lattice (`SAL 1.1.4`, Track B): the single source of truth
//! for the MIR uniqueness pass, the direct runtime and LLVM / Cranelift lowering, mirrored by
//! `models/sal_direct_own.qnt` (contract: `docs/design/SAL_1_1_4_OWNERSHIP.md`).
//! Lattice: `Exclusive ⊑ Shared ⊑ MaybeNull ⊑ Borrowed` and `Uninit ⊑ Moved ⊑ MaybeNull`. Only
//! `Exclusive` licenses [`MutAction::InPlaceReuse`] / [`DropAction::DirectFree`]; `Shared` and
//! `MaybeNull` keep the runtime `rc` check (copy-on-write / null-tolerant dec-ref); `Borrowed`
//! does neither. `Shared` is a live handle; a copy-on-write op on a `MaybeNull` (null or freed)
//! handle is a silent no-op, so only a live `Shared` handle can become `Exclusive` again.

use sal_core::ast::ParamMode;

/// Static ownership/uniqueness state of one handle local at one program point.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OwnState {
    /// Live handle with `rc == 1`, no alias and no active borrow (owner may reuse in place).
    Exclusive,
    /// Live (non-null) owned handle whose `rc` is unknown (`>= 1`).
    Shared,
    /// Owned handle that may be null or freed: null on some joined path (`Exclusive` ⊔ `Moved`),
    /// dropped, or of unknown origin (parameter, call result, field / slot / pattern load).
    MaybeNull,
    /// A `read` view or an owner with a live `Slice` borrow: no mutation, no drop.
    Borrowed,
    /// Moved out (the slot was zeroed): neither use nor drop.
    Moved,
    /// Declared but never written on any path (null slot).
    Uninit,
}

/// How a mutating container / box operation is lowered for a handle in a given state.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MutAction {
    /// `rc == 1` proven: call the `*_unique` entry point (no clone path, no mutex).
    InPlaceReuse,
    /// `rc` unknown: call the copy-on-write entry point (`rc > 1` clones, `rc == 1` mutates in place).
    CowClone,
    /// Mutation of a moved / uninitialized handle: fail closed (`MirError::Verify`).
    TrapUseAfterMove,
    /// Mutation through a `read` view or under a live slice borrow: fail closed.
    RejectBorrowed,
}

/// How a scope-exit `MirStmt::Drop` of a handle in a given state is lowered.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DropAction {
    /// `rc == 1` proven: free the storage directly (`sal_rt_*_drop_direct`).
    DirectFree,
    /// `rc` unknown or maybe-null: null-tolerant dec-ref, freeing at `rc == 0`.
    DecRefOrFree,
    /// Nothing is owned (moved, uninitialized, or borrowed): emit no call.
    NoOp,
}

/// Conservative join of the two states reaching a CFG merge (`If` / `Match` / loop head), i.e.
/// the least upper bound: `Borrowed` absorbs everything, non-owning states stay non-owning
/// (`Moved` ⊔ `Uninit` = `Moved`), live states stay live (`Exclusive` ⊔ `Shared` = `Shared`), and
/// any other disagreement (`Exclusive` ⊔ `Moved`, ...) is `MaybeNull`, whose drop is the
/// null-tolerant conditional [`DropAction::DecRefOrFree`].
#[must_use]
pub const fn join_branch(a: OwnState, b: OwnState) -> OwnState {
    use OwnState::{Borrowed, Exclusive, MaybeNull, Moved, Shared, Uninit};
    match (a, b) {
        (Borrowed, _) | (_, Borrowed) => Borrowed,
        (Exclusive, Exclusive) => Exclusive,
        (Uninit, Uninit) => Uninit,
        (Moved | Uninit, Moved | Uninit) => Moved,
        (Exclusive | Shared, Exclusive | Shared) => Shared,
        _ => MaybeNull,
    }
}

/// Copy a handle into a new owning local (`rc += 1`): returns `(source_after, copy)`. Both live
/// sides become `Shared`; a maybe-null source copies to `MaybeNull`, and so does a borrowed one
/// (it stays `Borrowed`, and a borrow may view a maybe-null owner); a null handle copies to null.
/// A copy that is the source's last use must be lowered as [`on_move`] (that is where reuse comes from).
#[must_use]
pub const fn on_copy(state: OwnState) -> (OwnState, OwnState) {
    match state {
        OwnState::Exclusive | OwnState::Shared => (OwnState::Shared, OwnState::Shared),
        OwnState::MaybeNull => (OwnState::MaybeNull, OwnState::MaybeNull),
        OwnState::Borrowed => (OwnState::Borrowed, OwnState::MaybeNull),
        OwnState::Moved | OwnState::Uninit => (state, state),
    }
}

/// Move a handle (`take` or last use): returns the destination state; the source becomes
/// [`OwnState::Moved`] and its slot is zeroed. Uniqueness travels with the value.
///
/// # Errors
/// Moving out of a borrow, a moved value, or an uninitialized value.
pub const fn on_move(state: OwnState) -> Result<OwnState, &'static str> {
    match state {
        OwnState::Exclusive | OwnState::Shared | OwnState::MaybeNull => Ok(state),
        OwnState::Borrowed => Err("cannot move out of a borrowed handle"),
        OwnState::Moved => Err("use of a moved handle"),
        OwnState::Uninit => Err("use of an uninitialized handle"),
    }
}

/// Take a `Slice` borrow: returns the owner's (and the view's) state while the borrow is live;
/// the pass saves the pre-borrow state and restores it with [`on_end_borrow`] at the view's end.
///
/// # Errors
/// Borrowing a moved or uninitialized handle.
pub const fn on_borrow_slice(state: OwnState) -> Result<OwnState, &'static str> {
    match state {
        OwnState::Exclusive | OwnState::Shared | OwnState::MaybeNull | OwnState::Borrowed => Ok(OwnState::Borrowed),
        OwnState::Moved => Err("borrow of a moved handle"),
        OwnState::Uninit => Err("borrow of an uninitialized handle"),
    }
}

/// Owner state when a borrow (slice view or `read` / `edit` argument) ends. `aliased` must be
/// `true` if the handle may have been copied meanwhile (from the view, or by an aliasing callee,
/// design rule R5): `saved` is then joined with `Shared`, so no alias slips past `Exclusive`.
#[must_use]
pub const fn on_end_borrow(saved: OwnState, aliased: bool) -> OwnState {
    if aliased { join_branch(saved, OwnState::Shared) } else { saved }
}

/// Plan a mutating operation (`push` / `set` / `insert` / `remove` / `own_set_word`).
#[must_use]
pub const fn plan_mutation(state: OwnState) -> MutAction {
    match state {
        OwnState::Exclusive => MutAction::InPlaceReuse,
        OwnState::Shared | OwnState::MaybeNull => MutAction::CowClone,
        OwnState::Borrowed => MutAction::RejectBorrowed,
        OwnState::Moved | OwnState::Uninit => MutAction::TrapUseAfterMove,
    }
}

/// State after a mutation. Only a copy-on-write op that `splits` (always isolates a shared
/// `rc > 1` buffer: `list_push` / `map_set` / `queue_push`) leaves a live `Shared` handle with a
/// fresh `rc == 1` buffer (`Exclusive`). A no-op one (duplicate `set_insert`, absent
/// `set_remove` / `map_remove`, out-of-bounds `list_set`, empty `queue_pop`) keeps `rc > 1`, and
/// one on a `MaybeNull` handle allocates nothing, so every other state is unchanged.
#[must_use]
pub const fn after_mutation(state: OwnState, splits: bool) -> OwnState {
    match state {
        OwnState::Shared if splits => OwnState::Exclusive,
        _ => state,
    }
}

/// Plan the scope-exit drop of an owning local.
#[must_use]
pub const fn plan_drop(state: OwnState) -> DropAction {
    match state {
        OwnState::Exclusive => DropAction::DirectFree,
        OwnState::Shared | OwnState::MaybeNull => DropAction::DecRefOrFree,
        OwnState::Borrowed | OwnState::Moved | OwnState::Uninit => DropAction::NoOp,
    }
}

/// Entry state of a handle parameter: `read` is a view; `edit` / `take` may alias, and a caller
/// may pass a null or moved-out handle (an FFI caller, a loop `take`), so `MaybeNull`.
#[must_use]
pub const fn entry_state(mode: ParamMode) -> OwnState {
    match mode {
        ParamMode::Read => OwnState::Borrowed,
        ParamMode::Edit | ParamMode::Take => OwnState::MaybeNull,
    }
}

#[cfg(test)]
mod tests {
    use super::{DropAction as D, MutAction as M, OwnState as S, *};

    const ALL: [S; 6] = [S::Exclusive, S::Shared, S::MaybeNull, S::Borrowed, S::Moved, S::Uninit];
    fn leq(a: S, b: S) -> bool { join_branch(a, b) == b }

    #[test]
    fn join_is_an_idempotent_commutative_associative_least_upper_bound() {
        let triples = ALL.into_iter().flat_map(|a| ALL.into_iter().flat_map(move |b| ALL.map(|c| (a, b, c))));
        for (a, b, c) in triples {
            let ab = join_branch(a, b);
            assert_eq!((join_branch(a, a), join_branch(a, S::Borrowed), ab), (a, S::Borrowed, join_branch(b, a)));
            assert!(leq(a, ab) && leq(b, ab) && (!(leq(a, c) && leq(b, c)) || leq(ab, c)), "{a:?} {b:?} {c:?}");
            assert_eq!(join_branch(ab, c), join_branch(a, join_branch(b, c)));
            let both = a == S::Exclusive && b == S::Exclusive;
            assert_eq!((plan_mutation(ab) == M::InPlaceReuse, plan_drop(ab) == D::DirectFree), (both, both));
            let owns = [a, b].iter().any(|s| matches!(s, S::Exclusive | S::Shared | S::MaybeNull));
            assert!(!owns || ab == S::Borrowed || plan_drop(ab) != D::NoOp, "join leaks {a:?} {b:?}");
        }
    }

    #[test]
    fn transition_table_is_locked() {
        let (e, sh, mn) = (S::Exclusive, S::Shared, S::MaybeNull);
        let joins = [(e, sh), (e, S::Moved), (sh, S::Uninit), (S::Uninit, S::Moved), (mn, e)];
        assert_eq!(joins.map(|(a, b)| join_branch(a, b)), [sh, mn, mn, S::Moved, mn]);
        let copies = [(sh, sh), (sh, sh), (mn, mn), (S::Borrowed, mn), (S::Moved, S::Moved), (S::Uninit, S::Uninit)];
        assert_eq!(ALL.map(on_copy), copies);
        assert_eq!(ALL.map(|s| on_move(s).ok()), [Some(e), Some(sh), Some(mn), None, None, None]);
        let b = Some(S::Borrowed);
        assert_eq!(ALL.map(|s| on_borrow_slice(s).ok()), [b, b, b, b, None, None]);
        assert_eq!([false, true].map(|a| on_end_borrow(e, a)), [e, sh]);
        assert_eq!(on_end_borrow(mn, true), mn);
        let muts = [M::InPlaceReuse, M::CowClone, M::CowClone, M::RejectBorrowed, M::TrapUseAfterMove, M::TrapUseAfterMove];
        assert_eq!(ALL.map(plan_mutation), muts);
        assert_eq!(ALL.map(|s| after_mutation(s, true)), [e, e, mn, S::Borrowed, S::Moved, S::Uninit]);
        assert_eq!(ALL.map(|s| after_mutation(s, false)), ALL, "a no-op mutation never promotes");
        assert_eq!(ALL.map(plan_drop), [D::DirectFree, D::DecRefOrFree, D::DecRefOrFree, D::NoOp, D::NoOp, D::NoOp]);
        assert_eq!([ParamMode::Read, ParamMode::Edit, ParamMode::Take].map(entry_state), [S::Borrowed, mn, mn]);
    }

    type World = (Vec<u32>, [(Option<usize>, S); 3]);

    /// Successors of `op` on locals `i -> j` (branch ops 2 / 4: both arms x both join orders;
    /// mutation op 5 splits a shared cell for `j > 0` and is a no-op on it for `j == 0`).
    fn step((rc, ls): &World, op: u8, i: usize, j: usize) -> Vec<World> {
        let (mut rc, mut ls, (cell, st)) = (rc.clone(), *ls, ls[i]);
        let free = i != j && ls[j].0.is_none() && matches!(ls[j].1, S::Moved | S::Uninit);
        let arms = |taken: World, skipped: World, src: S, dst: S| {
            let arms = [(taken.clone(), false), (taken, true), (skipped.clone(), false), (skipped, true)];
            arms.map(|(mut w, flip)| {
                let join = |a, b| if flip { join_branch(b, a) } else { join_branch(a, b) };
                (w.1[i].1, w.1[j].1) = (join(src, st), join(dst, S::Uninit));
                w
            })
            .to_vec()
        };
        match op {
            0 if cell.is_none() && st != S::Shared && rc.len() < 4 => {
                ls[i] = (Some(rc.len()), S::Exclusive);
                rc.push(1);
            }
            1 | 2 if free && st != S::Borrowed => {
                let (Some(c), before, (src, copy)) = (cell, (rc.clone(), ls), on_copy(st)) else { return vec![] };
                rc[c] += 1;
                (ls[i].1, ls[j]) = (src, (cell, copy));
                return if op == 1 { vec![(rc, ls)] } else { arms((rc, ls), before, src, copy) };
            }
            3 | 4 if free => {
                let (before, Ok(dst)) = ((rc.clone(), ls), on_move(st)) else { return vec![] };
                (ls[i], ls[j]) = ((None, S::Moved), (cell, dst));
                return if op == 3 { vec![(rc, ls)] } else { arms((rc, ls), before, S::Moved, dst) };
            }
            5 => match (plan_mutation(st), cell) {
                (M::InPlaceReuse, Some(c)) => assert_eq!(rc[c], 1, "in-place reuse of a shared cell"),
                // Copy-on-write on a null handle (or a no-op on a shared cell) changes no cell.
                (M::CowClone, _) => {
                    if let Some(c) = cell.filter(|&c| j > 0 && rc[c] > 1) {
                        (rc[c], ls[i].0) = (rc[c] - 1, Some(rc.len()));
                        rc.push(1);
                    }
                    ls[i].1 = after_mutation(st, j > 0);
                }
                _ => return vec![],
            },
            6 => {
                let (action, null_ok) = (plan_drop(st), cell.is_none() && plan_drop(st) != D::DirectFree);
                assert!(null_ok || (cell.is_some() && action != D::NoOp), "leak or null free: {st:?}");
                if let Some(c) = cell {
                    assert!(rc[c] == 1 || (action != D::DirectFree && rc[c] > 1), "unsound free");
                    rc[c] -= 1;
                }
                ls[i] = (None, S::Uninit);
            }
            _ => return vec![],
        }
        vec![(rc, ls)]
    }

    fn explore(w: &World, depth: u32) {
        for (c, &n) in w.0.iter().enumerate() {
            let refs = w.1.iter().filter(|l| l.0 == Some(c)).count();
            assert_eq!(usize::try_from(n).ok(), Some(refs), "inexact rc / use after free: {w:?}");
        }
        assert!(w.1.iter().all(|&(c, s)| s != S::Exclusive || c.is_some_and(|c| w.0[c] == 1)), "{w:?}");
        assert!(w.1.iter().all(|&(c, s)| s != S::Shared || c.is_some()), "null `Shared` handle: {w:?}");
        let ops = if depth == 0 { 0 } else { 7 };
        for (op, k) in (0..ops).flat_map(|op| (0..9).map(move |k| (op, k))) {
            for next in step(w, op, k / 3, k % 3) { explore(&next, depth - 1); }
        }
    }

    #[test]
    fn lattice_is_sound_against_concrete_refcounts() {
        explore(&(Vec::new(), [(None, S::Uninit); 3]), 5);
    }
}

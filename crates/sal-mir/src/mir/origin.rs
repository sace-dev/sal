//! Typed provenance of `SAL-MIR` functions and choices, and the export linkage derived from it.
//!
//! Lowering records once who made every function and choice, so no backend re-derives it from
//! a name: a program may declare `function __sal_foo` or `choice __sal_opt_custom { A, B }`
//! (monomorphization keeps every user name and spells its own synthesized items around them,
//! see `crate::mono`), so a `__sal_*` prefix alone never tells a user item from a compiler one.
//! [`assign_origins`] compares each lowered name with the declarations of the source module
//! and derives each function's [`MirLinkage`] from its origin and the `--entry` roots, which
//! every native, WASM and C backend then reads instead of a name.

use super::{EntryExports, MirModule};
use sal_core::ast::{Item, Module};
use std::collections::BTreeSet;

/// Name prefix of a monomorphized built-in `Option<T>` (`__sal_opt_<T>`).
const OPTION_PREFIX: &str = "__sal_opt_";

/// Name prefix of a monomorphized built-in `Result<T, E>` (`__sal_res_<T>_S<E>`).
const RESULT_PREFIX: &str = "__sal_res_";

/// Name prefix of a defunctionalized closure family (`__sal_fn_<S>`).
const FAMILY_PREFIX: &str = "__sal_fn_";

/// Name prefix of a synthesized structural `==` helper (`__sal_eq_<T>`).
const EQ_HELPER_PREFIX: &str = "__sal_eq_";

/// The first function or `extern` `module` declares whose name (or last `::` segment) is
/// spelled like a synthesized structural `==` helper. Name-keyed consumers of the spec view
/// (`FIR` sequence equality, Lean `decide (a = b)`, Quint `==`) read a call to one as derived
/// structural equality, so the spec view refuses such a declaration instead of trusting a name.
#[must_use]
pub fn user_eq_helper(module: &Module) -> Option<&str> {
    let is_eq = |name: &&str| name.rsplit("::").next().is_some_and(|last| last.starts_with(EQ_HELPER_PREFIX));
    module.items.iter().filter_map(|item| match item {
        Item::Fn(f) => Some(f.sig.name.as_str()),
        Item::ExternFn(sig) => Some(sig.name.as_str()),
        _ => None,
    }).find(is_eq)
}

/// Who made a [`super::MirFunction`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub enum MirFnOrigin {
    /// Declared by the program (a non-generic, first-order `function`).
    #[default]
    User,
    /// Synthesized by the compiler: a generic or higher-order instance, a lifted closure, a
    /// structural `==` / `<` / `hash` helper, a closure dispatcher, a `test` or law harness, or
    /// a contract predicate.
    Synth,
    /// The `requires`-free `--proofs` clone of the function `original`.
    ProvedClone { original: String },
}

/// Whether a function's object (native, WASM or C) symbol is exported.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MirLinkage {
    /// A global symbol: a user function that is an `--entry` root (every one without `--entry`).
    #[default]
    Export,
    /// Local to its object: every synthesized function and every non-root user function.
    Internal,
}

/// Who made a [`super::MirChoice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum MirChoiceOrigin {
    /// Declared by the program (or an instance of a generic `choice` it declares).
    #[default]
    User,
    /// A monomorphized built-in `Option<T>` (variants `<choice>__None` / `<choice>__Some`).
    Option,
    /// A monomorphized built-in `Result<T, E>` (variants `<choice>__Ok` / `<choice>__Err`).
    Result,
    /// A defunctionalized closure family.
    ClosureFamily,
}

impl MirChoiceOrigin {
    /// The origin of a choice that monomorphization synthesized (never a user declaration).
    fn of_synthesized(name: &str) -> Self {
        if name.starts_with(OPTION_PREFIX) {
            Self::Option
        } else if name.starts_with(RESULT_PREFIX) {
            Self::Result
        } else if name.starts_with(FAMILY_PREFIX) {
            Self::ClosureFamily
        } else {
            Self::User
        }
    }

    /// The built-in origin of choice `name` when only names are known (`FIR`, generated law
    /// inputs): a built-in `Option` / `Result` instance spells every variant `<name>__<variant>`
    /// with one of its own variants, which a user choice `__sal_opt_custom { A, B }` never does.
    /// Prefer [`super::MirChoice::origin`] whenever the `SAL-MIR` choice is at hand.
    #[must_use]
    pub fn of_variants<'v>(name: &str, variants: impl IntoIterator<Item = &'v str>) -> Self {
        let own: &[&str] = match Self::of_synthesized(name) {
            Self::Option => &["None", "Some"],
            Self::Result => &["Ok", "Err"],
            _ => return Self::User,
        };
        let mut variants = variants.into_iter().peekable();
        let builtin = variants.peek().is_some()
            && variants.all(|v| v.strip_prefix(name).and_then(|v| v.strip_prefix("__")).is_some_and(|v| own.contains(&v)));
        if builtin { Self::of_synthesized(name) } else { Self::User }
    }
}

// @sace-calls of_synthesized
// @sace-calls from_entries
// @sace-calls fn_is_internal
/// Record the origin of every function and choice of `mir`, lowered from `resolved` (the
/// namespace-resolved module before monomorphization), and each function's linkage: exported
/// only for a user function that `entries` exports (every user function without `entries`).
/// A name holding `#` or `$` (a `test` harness, a contract predicate, a `--proofs` clone) is
/// one no SAL identifier can spell, so it is never a user function.
pub(super) fn assign_origins(mir: &mut MirModule, resolved: &Module, entries: Option<&[&str]>) {
    let (mut fns, mut choices) = (BTreeSet::new(), BTreeSet::new());
    for item in &resolved.items {
        match item {
            Item::Fn(f) => {
                fns.insert(f.sig.name.as_str());
            }
            Item::Choice(c) => {
                choices.insert(c.name.as_str());
            }
            _ => {}
        }
    }
    for c in mir.choices.values_mut() {
        c.origin = if choices.contains(c.name.as_str()) { MirChoiceOrigin::User } else { MirChoiceOrigin::of_synthesized(&c.name) };
    }
    let exports = entries.map(|roots| EntryExports::from_entries(roots, mir.functions.iter().map(|f| f.name.as_str())));
    for f in &mut mir.functions {
        let user = fns.contains(f.name.as_str()) && !f.name.contains(['#', '$']);
        f.origin = if user { MirFnOrigin::User } else { MirFnOrigin::Synth };
        let exported = user && exports.as_ref().is_none_or(|x| !x.fn_is_internal(&f.name));
        f.linkage = if exported { MirLinkage::Export } else { MirLinkage::Internal };
    }
}

//! Release-only `SAL-MIR` thinning passes (Pre-Bootstrap Wave 4).
//!
//! Nothing here runs during `sal check`, `sal run`, `sal test` or a plain dev `sal build`:
//! the LLVM backend (`--release` / `--size`) and the WASM backend (only with `--release`,
//! `--size` or `--proofs`) call these passes on their prepared `SAL-MIR`, so the dev loop pays
//! zero cost for them (Fast-Path Firewall).
//!
//! Every pass is bounded by construction, never a global fixed point:
//!
//! * [`specialize`] (4D) clones an internal callee of at most [`MAX_SPEC_STMTS`] statements
//!   once per distinct set of literal constant arguments (`Bool`, `Int*`, unit-only `choice`
//!   mode / policy tags), at most [`MAX_SPEC_CLONES`] times per callee, in one walk.
//! * [`variant_thin`] (4A, `--proofs` only, right before the proof link): dead `Err` / `None`
//!   arms and returns, internal always-`Ok` / `Some` helpers unboxed to their payload, and
//!   single-variant internal choices erased to tag-free records; never an exported ABI change,
//!   certificates re-anchored exactly, and the untouched module relinked if the result does not
//!   verify (bounded: its whole-module analyses run a fixed number of rounds).
//! * [`int_narrow`] (4C) narrows locals, `for` counters and private record fields by sound
//!   `WideInt` ranges in a bounded number of rounds, fail-closed; [`thin_module`] runs it only
//!   when [`ThinProfile::thins`] (a dev profile never enters it).

pub mod int_narrow;
pub mod specialize;
mod spec_body;
pub mod variant_thin;

pub use int_narrow::{NarrowConfig, NarrowReport, narrow_integers};
pub use specialize::{SpecReport, specialize_constants};
pub use variant_thin::{ProvedVariant, VariantThin, ensures_variant, link_proved_thin};

use crate::mir::{MirExpr, MirExprKind, MirModule, MirStmt, MirType};

/// Largest callee, in `SAL-MIR` statements (nested ones included), that is ever specialized.
pub const MAX_SPEC_STMTS: usize = 60;

/// Most specialized clones of one callee; further constant call sites keep the generic callee.
pub const MAX_SPEC_CLONES: usize = 4;

/// A literal constant argument a callee may be specialized on.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SpecConst {
    Bool(bool),
    /// An in-range literal of the parameter's own integer width.
    Int(i128),
    /// The tag of a field-less variant of a unit-only `choice` (a mode / policy enum).
    Tag(i64),
}

impl SpecConst {
    /// The constant `arg` is when it is a literal of type `ty` (a type [`spec_param_type`]
    /// accepts; this only matches the literal's shape).
    #[must_use]
    pub fn of(arg: &MirExpr, ty: &MirType) -> Option<Self> {
        if arg.ty != *ty {
            return None;
        }
        match (&arg.kind, ty) {
            (MirExprKind::Bool(b), MirType::Bool) => Some(Self::Bool(*b)),
            (MirExprKind::Int(n), MirType::Int(w)) if w.in_range(*n) => Some(Self::Int(*n)),
            (MirExprKind::Variant { choice, tag, fields }, MirType::Choice(c)) if choice == c && fields.is_empty() => Some(Self::Tag(*tag)),
            _ => None,
        }
    }

    /// The literal expression of type `ty` holding this constant (`ty` is the type it came from).
    #[must_use]
    pub fn literal(self, ty: &MirType) -> MirExpr {
        let kind = match (self, ty) {
            (Self::Bool(b), _) => MirExprKind::Bool(b),
            (Self::Int(n), _) => MirExprKind::Int(n),
            (Self::Tag(tag), MirType::Choice(c)) => MirExprKind::Variant { choice: c.clone(), tag, fields: Vec::new() },
            (Self::Tag(tag), _) => MirExprKind::Int(i128::from(tag)),
        };
        MirExpr::new(ty.clone(), kind)
    }
}

/// `true` for the parameter types specialization substitutes: `Bool`, every integer width, and
/// unit-only `choice` types (every variant field-less).
#[must_use]
pub fn spec_param_type(ty: &MirType, module: &MirModule) -> bool {
    match ty {
        MirType::Bool | MirType::Int(_) => true,
        MirType::Choice(c) => module.choices.get(c).is_some_and(|ch| !ch.variants.is_empty() && ch.variants.iter().all(|v| v.fields.is_empty())),
        _ => false,
    }
}

// @sace-calls for_each_stmt
/// `true` when `body` holds at most `limit` statements (nested bodies included, one `O(n)`
/// pre-order walk).
#[must_use]
pub fn within_stmt_budget(body: &[MirStmt], limit: usize) -> bool {
    let mut n = 0usize;
    crate::mir::refs::for_each_stmt(body, &mut |_| n = n.saturating_add(1));
    n <= limit
}

/// The build flags the thinning gate reads.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct ThinProfile {
    /// `--release`.
    pub release: bool,
    /// `--size`.
    pub size: bool,
    /// `--proofs`: certified facts are being consumed.
    pub proofs: bool,
}

impl ThinProfile {
    /// The profile of a release build (every LLVM build is one).
    #[must_use]
    pub const fn release() -> Self {
        Self { release: true, size: false, proofs: false }
    }

    /// `true` when Wave 4 thinning passes run for this build. A dev profile (no flag set) is the
    /// Fast-Path Firewall: no thinning pass is ever entered.
    #[must_use]
    pub const fn thins(self) -> bool {
        self.release || self.size || self.proofs
    }
}

// @sace-calls thins
// @sace-calls narrow_integers
/// Runs every enabled thinning pass on `module` for `profile` (nothing for a dev profile).
///
/// # Errors
///
/// Returns [`crate::MirError`] if a pass fails after its own verification succeeded.
pub fn thin_module(module: &mut crate::MirModule, profile: ThinProfile, narrow: &NarrowConfig) -> Result<Option<NarrowReport>, crate::MirError> {
    if !profile.thins() {
        return Ok(None);
    }
    narrow_integers(module, narrow).map(Some)
}

#[cfg(test)]
mod thin_gate_tests {
    use super::{NarrowConfig, ThinProfile, thin_module};

    #[test]
    fn only_release_size_or_proofs_builds_thin() -> Result<(), String> {
        assert!(!ThinProfile::default().thins(), "a dev build never thins");
        for p in [ThinProfile::release(), ThinProfile { size: true, ..ThinProfile::default() }, ThinProfile { proofs: true, ..ThinProfile::default() }] {
            assert!(p.thins(), "{p:?}");
        }
        let src = "function f() returns Int\n  var s = 0\n  for i in 0..10\n    s = s + 1\n  end\n  return s\nend\n";
        let module = sal_core::parse_module(src).map_err(|e| e.to_string())?;
        sal_core::check_module(&module).map_err(|e| e.to_string())?;
        let mut mir = crate::lower_module_to_mir(&module, None).map_err(|e| e.to_string())?;
        let before = mir.clone();
        let cfg = NarrowConfig { stage: crate::mir::MirVerifyStage::Base, ..NarrowConfig::default() };
        assert_eq!(thin_module(&mut mir, ThinProfile::default(), &cfg).map_err(|e| e.to_string())?, None);
        assert_eq!(mir, before, "the dev profile leaves MIR untouched");
        let report = thin_module(&mut mir, ThinProfile::release(), &cfg).map_err(|e| e.to_string())?;
        assert!(report.is_some_and(|r| r.locals.iter().any(|l| l.contains("i Int64 -> Int32"))));
        Ok(())
    }
}

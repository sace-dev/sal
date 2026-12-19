//! Functional IR (`FIR`): the shared verification view of post-mono, post-opt `SAL-MIR`.
//!
//! `FIR` is a small pure expression language that `sal emit lean`, `law` property tests, the
//! SMT encoders and the proof cache all consume, so they agree on one exact semantics:
//!
//! * every operation that can fault is an explicit [`FirExpr::Check`] with a deterministic
//!   [`SiteId`] (see [`crate::mir::sites`]) and the [`FaultKind`] the native backends trap with;
//!   every other operation ([`FirPrim`]) is total;
//! * mutable locals become fresh immutable bindings: branches that assign outer locals join
//!   through a multi-binding [`FirExpr::Let`], and a `for` loop is a [`FirExpr::ForRange`] fold
//!   over its explicit state variables;
//! * short-circuit `a and b` is `Ite(a, b, false)` and `a or b` is `Ite(a, true, b)`, so every
//!   check inside `b` is guarded by `a`;
//! * contracts come from the [`crate::spec`] side-table: each function carries its `requires`
//!   clauses (assumptions) and `ensures` clauses (obligations, one site each), and every call
//!   to a function with `requires` checks each clause first ([`FirExpr::Requires`]);
//! * an `edit` parameter is passed by value and returned updated: with `edit` parameters, a
//!   function's [`FirExpr::Ret`] carries `Tuple([result, edit_1, ..])`.
//!
//! Every `law` lowers to a [`FirLaw`]: its `requires` clauses (assumptions) and `ensures`
//! clauses (obligations, one site each) as closed predicates over the law's parameters.
//!
//! `FIR` 3.2 adds pure `List<T>`, `Bytes` and `String` values (see `seq.rs`); `FIR` 3.3 erases
//! copy-on-write `Own<T>` boxes, so recursive `choice` / `record` types lower (see `adt.rs`).
//! Anything `FIR` cannot represent exactly (unspecified `while`, `break`, floats, string views,
//! other runtime containers, effects but `alloc`, `extern` calls) fails with [`FirError::Unsupported`]
//! instead of being approximated. [`print_fir_fn`] is the canonical, alpha-normalized printer
//! whose output is the input of proof-cache hashes.

mod adt;
mod control;
mod decimal;
mod expr;
mod lower;
mod print;
mod seq;
mod seq_alias;

pub use crate::mir::sites::{ObligationSite, SiteId, SiteKind, SitePart};
pub use adt::{fir_owner_recursion, fir_recursive_types};
pub use decimal::{DEC_FIXED_SCALE, dec_fixed_text, dec_from_fixed_text};
pub use print::{print_fir_fn, print_fir_module};

use crate::{mir::MirError, spec::{MirLaw, SpecModule, is_spec_predicate, lower_module_to_spec_mir}, trap::TrapCode};
use sal_core::{ast::{LawProof, Module}, numeric::IntWidth};
use std::collections::BTreeMap;
use thiserror::Error;

/// Why a function cannot be lowered to `FIR`.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum FirError {
    #[error("FIR v2 does not support {feature} (in `{fn_name}`)")]
    Unsupported { feature: String, fn_name: String },
    #[error("no function `{0}` in the spec module")]
    UnknownFunction(String),
    #[error("FIR lowering invariant violated in `{fn_name}`: {message}")]
    Internal { fn_name: String, message: String },
    #[error(transparent)]
    Mir(#[from] MirError),
}

/// The fault a failed check raises (the single [`TrapCode`] authority of the native backends).
pub type FaultKind = TrapCode;

/// `FIR` value types (nominal records and choices are defined in [`FirModule`]).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FirType {
    Unit,
    Bool,
    Int(IntWidth),
    /// SAL's exact `Decimal128`, as the fixed-point integer `value * 10^28` (see `decimal.rs`).
    Decimal,
    Record(String),
    Choice(String),
    Array(Box<FirType>, usize),
    Slice(Box<FirType>),
    /// `FIR` 3.2 pure sequences (`seq.rs`): `List<T>`, and `Bytes` / `String` (UTF-8) of `UInt8`.
    List(Box<FirType>), Bytes, String,
    /// Multi-value join / loop state / `edit` return (`Tuple([])` is never built; see `Unit`).
    Tuple(Vec<FirType>),
}

/// A local variable (unique per function; printed alpha-normalized).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FirVar(pub u32);

/// A binder: variable, type, and the MIR name it came from (a hint, never printed).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FirBind {
    pub var: FirVar,
    pub ty: FirType,
    pub hint: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FirParam {
    pub bind: FirBind,
    /// `edit` parameter: its final value is returned after the result.
    pub edit: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirLit {
    Unit,
    Bool(bool),
    Int(i128, IntWidth),
    /// A `Decimal` in normal form: `mantissa * 10^-scale` (`scale <= 28`).
    Dec(i128, u8),
}

/// Comparison operators (operands of one integer width, or `Bool` when the width is `None`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirCmp { Eq, Ne, Lt, Le, Gt, Ge }

/// Total primitive operations. Integer arithmetic wraps (two's complement) and division
/// truncates toward zero, but every partial use sits under the [`FirExpr::Check`] of its
/// side-condition predicate (`AddOk`, `NonZero`, `DivOk`, `CountOk`, `CastOk`, `IndexOk`, ...),
/// so a wrapped value is never observed. `Shr` is arithmetic on signed widths.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FirPrim {
    Add(IntWidth), Sub(IntWidth), Mul(IntWidth), Wrap(crate::mir::WrapOp, IntWidth),
    Div(IntWidth), Rem(IntWidth), Neg(IntWidth),
    BitAnd(IntWidth), BitOr(IntWidth), BitXor(IntWidth), BitNot(IntWidth),
    Shl(IntWidth), Shr(IntWidth), RotL(IntWidth), RotR(IntWidth),
    /// Count over the width-bit two's-complement pattern, as an `Int64` in `0..=bits`.
    BitCount(crate::mir::BitCount, IntWidth),
    Cast { from: IntWidth, to: IntWidth },
    Cmp(FirCmp, Option<IntWidth>),
    Not,
    /// `a op b` is in range of the width.
    AddOk(IntWidth), SubOk(IntWidth), MulOk(IntWidth), NegOk(IntWidth),
    /// `b != 0`.
    NonZero(IntWidth),
    /// `not (a == MIN and b == -1)`.
    DivOk(IntWidth),
    /// `0 <= count < bit_width(w)` (the count has its own integer type).
    CountOk(IntWidth),
    /// The value fits the target width.
    CastOk { from: IntWidth, to: IntWidth },
    /// `0 <= index < len` for a fixed array of `len` elements.
    IndexOk(usize),
    ArrayGet, ArraySet, AsSlice, SliceLen,
    /// `0 <= index < sliceLength(s)`.
    SliceIndexOk,
    SliceGet, SliceSet,
    /// `0 <= start <= stop <= sliceLength(s)`.
    SubSliceOk,
    SubSlice,
    /// Exact `Decimal` arithmetic on fixed-point values (`DecMul` divides `a * b` by `10^28`), the exact
    /// integer-to-`Decimal` widening, and `Dec*Ok`: the exact result is a `Decimal128` (`decimal.rs`).
    DecAdd, DecSub, DecMul, DecNeg, DecFromInt(IntWidth), DecCmp(FirCmp), DecAddOk, DecSubOk, DecMulOk,
    /// `FIR` 3.2 sequences (`seq.rs`): length, `0 <= index < length`, total read, a write that leaves
    /// an out-of-range index unchanged, append, `0 <= start <= stop <= length`, total
    /// sub-sequence, and element-wise equality.
    SeqLen, SeqIndexOk, SeqGet, SeqSet, SeqPush, SeqSliceOk, SeqSlice, SeqEq,
    /// Unary loop-step constructors, only at tails of exiting loop bodies. Next and Break carry
    /// the packed current state; Return carries the function result (with any edit outputs),
    /// bypassing the loop's Let.
    LoopNext, LoopBreak, LoopReturn,
}

/// A `FIR` expression.
#[derive(Debug, Clone, PartialEq)]
pub enum FirExpr {
    Lit(FirLit),
    Var(FirVar),
    /// The all-zero value of a type (`SAL-MIR` `Zero`; tag 0 for a choice).
    Default(FirType),
    /// One binder: `value` itself; none: evaluate `value` for its checks and discard it;
    /// several: destructure a `Tuple`.
    Let { binds: Vec<FirBind>, value: Box<FirExpr>, body: Box<FirExpr> },
    Ite { cond: Box<FirExpr>, then_e: Box<FirExpr>, else_e: Box<FirExpr> },
    Match { scrutinee: Box<FirExpr>, arms: Vec<FirArm> },
    /// Pure user function call (returns `Tuple([result, edits..])` with `edit` parameters).
    Call { callee: String, args: Vec<FirExpr> },
    /// `requires` clause `clause` of `callee` applied to the call's arguments.
    Requires { callee: String, clause: u32, args: Vec<FirExpr> },
    /// Record (`variant: None`) or choice variant constructor.
    Ctor { ty: FirType, variant: Option<(String, i64)>, fields: Vec<(String, FirExpr)> },
    Field { base: Box<FirExpr>, field: String },
    /// Functional record update `{ base with field := value }`.
    With { base: Box<FirExpr>, field: String, value: Box<FirExpr> },
    Tuple(Vec<FirExpr>),
    Array(Vec<FirExpr>),
    Prim { op: FirPrim, args: Vec<FirExpr> },
    /// Continue with `then` if `cond` holds, else fault with `fault` at `site`.
    Check { site: SiteId, cond: Box<FirExpr>, fault: FaultKind, then: Box<FirExpr> },
    /// Fold `body` over `var in start..end` (`start >= end`: no iteration) from `init`; `body`
    /// sees the current `state` and yields the next one; the whole yields the final state
    /// (one value, `Unit` for none, or a `Tuple`).
    ForRange {
        var: FirBind, start: Box<FirExpr>, end: Box<FirExpr>,
        invariants: Vec<FirExpr>, clause_sites: Vec<SiteId>,
        state: Vec<FirBind>, init: Vec<FirExpr>,
        body: Box<FirExpr>,
    },
    Forall { var: FirBind, lo: Box<FirExpr>, hi: Box<FirExpr>, body: Box<FirExpr> },
    Exists { var: FirBind, lo: Box<FirExpr>, hi: Box<FirExpr>, body: Box<FirExpr> },
    While {
        cond: Box<FirExpr>, invariants: Vec<FirExpr>, clause_sites: Vec<SiteId>, decreases: Option<Box<FirExpr>>,
        body: Box<FirExpr>,
        state: Vec<FirBind>, init: Vec<FirExpr>,
    },
    /// Return from the function (or clause).
    Ret(Box<FirExpr>),
}

#[derive(Debug, Clone, PartialEq)]
pub struct FirArm {
    pub pattern: FirPattern,
    pub body: FirExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FirPattern {
    Wildcard,
    Int(i128),
    Bool(bool),
    /// Variant `name` (tag `tag`) binding payload fields.
    Variant { name: String, tag: i64, binds: Vec<(String, FirBind)> },
}

/// One contract clause as a closed predicate over `params`.
#[derive(Debug, Clone, PartialEq)]
pub struct FirClause {
    pub index: u32,
    /// The obligation site of an `ensures` clause (`requires` clauses are assumptions).
    pub site: Option<SiteId>,
    pub params: Vec<FirBind>,
    pub body: FirExpr,
}

#[derive(Debug, Clone, PartialEq)]
pub struct FirFn {
    pub name: String,
    pub params: Vec<FirParam>,
    pub ret: FirType,
    pub requires: Vec<FirClause>,
    pub ensures: Vec<FirClause>,
    pub body: FirExpr,
    /// Every obligation site, in [`SiteId`] order.
    pub sites: Vec<ObligationSite>,
    /// True when this function declares `target(...)` overrides (callers must verify modularly).
    pub has_target_overrides: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FirRecord {
    pub name: String,
    pub fields: Vec<(String, FirType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FirVariant {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<(String, FirType)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FirChoice {
    pub name: String,
    pub variants: Vec<FirVariant>,
}

/// A `law`: for all `params` satisfying every `requires` clause, every `ensures` clause holds
/// (each clause is a closed `Bool` predicate over its own copy of the parameters).
#[derive(Debug, Clone, PartialEq)]
pub struct FirLaw {
    pub name: String,
    pub params: Vec<FirBind>,
    pub requires: Vec<FirClause>,
    pub ensures: Vec<FirClause>,
    pub proof: LawProof,
    /// Every obligation site, in [`SiteId`] order.
    pub sites: Vec<ObligationSite>,
}

impl FirLaw {
    /// The law as a body-less `Bool` function carrying its clauses (for type collection and
    /// the canonical printer).
    #[must_use]
    pub fn as_fn_shell(&self) -> FirFn {
        let params = self.params.iter().map(|b| FirParam { bind: b.clone(), edit: false }).collect();
        FirFn { name: self.name.clone(), params, ret: FirType::Bool, requires: self.requires.clone(), ensures: self.ensures.clone(),
            body: FirExpr::Lit(FirLit::Bool(true)), sites: self.sites.clone(), has_target_overrides: false }
    }
}

/// Lowered functions and laws plus every record / choice they reach.
#[derive(Debug, Clone, PartialEq, Default)]
pub struct FirModule {
    pub records: BTreeMap<String, FirRecord>,
    pub choices: BTreeMap<String, FirChoice>,
    pub functions: Vec<FirFn>,
    pub laws: Vec<FirLaw>,
}

impl FirModule {
    #[must_use]
    pub fn function(&self, name: &str) -> Option<&FirFn> {
        self.functions.iter().find(|f| f.name == name)
    }

    #[must_use]
    pub fn law(&self, name: &str) -> Option<&FirLaw> {
        self.laws.iter().find(|l| l.name == name)
    }

        /// True when `name` has `target(...)` overrides (flagged on `FirFn` or via `#target_` companion).
    #[must_use]
    pub fn fn_has_target_overrides(&self, name: &str) -> bool {
        self.function(name).is_some_and(|f| f.has_target_overrides) || self.functions.iter().any(|f| sal_core::target_override_base_name(&f.name) == Some(name))
    }
}

// @sace-calls lower_module_to_spec_mir
// @sace-calls lower_spec_to_fir
/// Lower `module` (optionally tree-shaken to `entries`) to `FIR`.
///
/// # Errors
/// [`FirError::Unsupported`] for the first function using a v1-unsupported feature, or the
/// underlying [`MirError`].
pub fn lower_module_to_fir(module: &Module, entries: Option<&[&str]>) -> Result<FirModule, FirError> {
    lower_spec_to_fir(&lower_module_to_spec_mir(module, entries)?)
}

// @sace-calls lower_fir_fn
// @sace-calls lower_fir_law
// @sace-calls as_fn_shell
// @sace-calls fir_reachable_types
/// Lower every function and law of `spec` (clause predicates are attached to their owners).
///
/// # Errors
/// [`FirError`] from the first function or law that cannot be lowered.
pub fn lower_spec_to_fir(spec: &SpecModule) -> Result<FirModule, FirError> {
    let mut out = FirModule::default();
    for f in spec.mir.functions.iter().filter(|f| !is_spec_predicate(&f.name)) {
        out.functions.push(lower_fir_fn(spec, &f.name)?);
    }
    for law in &spec.laws {
        out.laws.push(lower_fir_law(spec, law)?);
    }
    let shells: Vec<FirFn> = out.laws.iter().map(FirLaw::as_fn_shell).collect();
    let (records, choices) = lower::fir_reachable_types(spec, out.functions.iter().chain(&shells))?;
    out.records = records;
    out.choices = choices;
    Ok(out)
}

// @sace-calls lower_fir_fn
// @sace-calls lower_fir_law
// @sace-calls fir_partial_types
/// [`lower_spec_to_fir`] that skips what cannot be lowered: every function and law that
/// lowers, plus the name and error of each one that does not. Types are checked per item:
/// only an item that itself reaches a type `FIR` cannot represent is skipped.
#[must_use]
pub fn lower_spec_to_fir_partial(spec: &SpecModule) -> (FirModule, Vec<(String, FirError)>) {
    let mut out = FirModule::default();
    let mut skipped = Vec::new();
    for f in spec.mir.functions.iter().filter(|f| !is_spec_predicate(&f.name)) {
        match lower_fir_fn(spec, &f.name) {
            Ok(x) => out.functions.push(x),
            Err(e) => skipped.push((f.name.clone(), e)),
        }
    }
    for law in &spec.laws {
        match lower_fir_law(spec, law) {
            Ok(x) => out.laws.push(x),
            Err(e) => skipped.push((law.name.clone(), e)),
        }
    }
    lower::fir_partial_types(spec, &mut out, &mut skipped);
    (out, skipped)
}

// @sace-calls fir_lower_fn
/// Lower one function of `spec` (with its contract) to `FIR`.
///
/// # Errors
/// [`FirError::UnknownFunction`], [`FirError::Unsupported`], or [`FirError::Internal`].
pub fn lower_fir_fn(spec: &SpecModule, name: &str) -> Result<FirFn, FirError> {
    lower::fir_lower_fn(spec, name)
}

// @sace-calls fir_lower_law
/// Lower one `law` of `spec` (its clause predicates) to `FIR`.
///
/// # Errors
/// [`FirError::UnknownFunction`] for a missing predicate, [`FirError::Unsupported`], or
/// [`FirError::Internal`].
pub fn lower_fir_law(spec: &SpecModule, law: &MirLaw) -> Result<FirLaw, FirError> {
    lower::fir_lower_law(spec, law)
}

// @sace-calls fir_number_sites
/// The contract-aware obligation sites of function `name` (the ids its `FIR` checks use):
/// own `requires` clauses, then the body (with a `Requires` site per callee `requires` clause
/// at each call), then own `ensures` clauses (their inner sites, then the clause's `Ensures`).
///
/// # Errors
/// [`FirError::UnknownFunction`] if `spec` has no function `name`.
pub fn fn_obligation_sites(spec: &SpecModule, name: &str) -> Result<Vec<ObligationSite>, FirError> {
    Ok(lower::fir_number_sites(spec, name)?.sites)
}

impl FirExpr {
    /// Visit every direct child expression of `self` in deterministic left-to-right order.
    pub fn for_each_child<'a>(&'a self, f: &mut impl FnMut(&'a Self)) {
        match self {
            Self::Lit(_) | Self::Var(_) | Self::Default(_) => {}
            Self::Field { base: x, .. } | Self::Ret(x) => f(x),
            Self::Let { value: a, body: b, .. } | Self::With { base: a, value: b, .. } | Self::Check { cond: a, then: b, .. } => {
                f(a);
                f(b);
            }
            Self::Ite { cond: a, then_e: b, else_e: c } | Self::Forall { lo: a, hi: b, body: c, .. } | Self::Exists { lo: a, hi: b, body: c, .. } => {
                f(a);
                f(b);
                f(c);
            }
            Self::Match { scrutinee, arms } => {
                f(scrutinee);
                arms.iter().for_each(|a| f(&a.body));
            }
            Self::Ctor { fields, .. } => fields.iter().for_each(|(_, v)| f(v)),
            Self::Call { args, .. } | Self::Requires { args, .. } | Self::Tuple(args) | Self::Array(args) | Self::Prim { args, .. } => {
                args.iter().for_each(f);
            }
            Self::While { cond, invariants, decreases, body, init, .. } => {
                f(cond);
                init.iter().chain(invariants).chain(decreases.as_deref()).for_each(&mut *f);
                f(body);
            }
            Self::ForRange { start, end, invariants, init, body, .. } => {
                invariants.iter().for_each(&mut *f);
                f(start);
                f(end);
                init.iter().for_each(&mut *f);
                f(body);
            }
        }
    }
}

pub mod site_spans;

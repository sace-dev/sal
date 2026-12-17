#![forbid(unsafe_code)]
//! Structured, typed SAL middle IR (`SAL-MIR`).
//!
//! `SAL-MIR` sits between the checked `sal_core` AST and every backend. It keeps structured
//! control flow (`If`, `While`, `Match`) so SSA backends (LLVM IR, Cranelift) and structured
//! backends (WASM, source emitters) can both consume it, and it makes every implicit rule explicit:
//!
//! * every parameter, local, field, and expression carries a resolved [`MirType`] (nominal
//!   `unit` aliases are resolved down to their layout type; `edit`/`read`/`take` modes are kept);
//! * `must` metadata is erased (already verified by `sal-core`);
//! * `requires` / `ensures` / `old(...)` become entry [`MirStmt::TrapIf`] checks, entry `old`
//!   snapshot `Let`s, and exit `TrapIf` checks on every return and fallthrough path;
//! * `--entry` tree-shaking keeps only transitively reachable functions, externs, and types;
//! * namespaced items keep their qualified `a::b::name` (see [`mangle_symbol`] for linking);
//! * `if` / `match` expressions, `&&` / `||` with effectful right operands, and `assert*`
//!   become explicit preamble statements (never evaluating a short-circuited operand);
//! * constant integer/float/bool/bitwise operations are folded without ever folding a trap;
//! * generics are monomorphized first ([`crate::monomorphize_module`]), so `Option` / `Result`
//!   are plain choices and structural `==` / `<` / `hash` are ordinary helper functions;
//! * `Own<T>` boxes follow MVS: a borrowed value copied into an owning position is deep-cloned
//!   ([`MirExprKind::DeepClone`]), `take` and last uses move (the source is zeroed), and every
//!   owned local is released by an explicit [`MirStmt::Drop`] on scope exit, overwrite,
//!   `break` / `continue`, and `return`;
//! * typed containers keep their element types ([`MirType::Container`]); elements must be one
//!   64-bit word (multi-word aggregates fail closed in `verify_mir` rather than auto-boxing);
//! * `Slice<T>` / `StrSlice` are three-word borrowed views ([`ViewOp`]) with no heap allocation.

pub use layout::{checked_type_size, relayout};
use thiserror::Error;

mod array_get;
mod ast_helpers;
mod branch;
pub mod container_layout;
mod contracts;
mod expr;
mod float_math;
pub mod ffi_abi;
mod intrinsics;
pub(crate) mod layout;
mod lower;
mod opt;
pub mod origin;
pub mod own_pass;
pub mod own_state;
mod poly;
pub mod prop_shape;
pub mod props;
mod reach;
mod refined_guards;
pub(crate) mod refs;
mod scope;
pub mod secret_scrub;
mod specs;
pub mod sites;
mod stmt;
mod ty;
mod verify;
mod verify_expr;
mod verify_own;

pub use opt::{fold_constants, optimize_mir};
pub use refs::{body_slices_arrays, module_slices_lists, redirect_calls};
pub use sites::{ObligationSite, SiteId, SiteKind, SiteNode, SitePart, obligation_site_nodes, obligation_sites};
pub use reach::{EntryExports, NS_PREFIX, demangle_symbol, extern_symbol, mangle_symbol, resolve_entry, retain_reachable_items};
pub use ty::ViewOp;
pub use sal_core::builtins::float_math::FloatOp;
pub use origin::{MirChoiceOrigin, MirFnOrigin, MirLinkage};
pub(crate) use lower::lower_module_to_mir_spanned;
pub use verify::{MirVerifyStage, mir_match_exhaustive, verify_mir, verify_mir_at, verify_mir_native};

use sal_core::{ast::{BinOp, Item, Module, ParamMode, UnaryOp}, numeric::IntWidth};
use std::collections::BTreeMap;

/// Trap code for checked integer overflow (including signed `MIN / -1` and `MIN % -1`) and
/// runtime (`sal_rt_*`) arithmetic errors, matching `sal_core::numeric::ArithError::Overflow`.
pub const TRAP_OVERFLOW: u8 = 1;

/// Trap code for integer division or remainder by zero (`MIN / -1` is [`TRAP_OVERFLOW`]).
pub const TRAP_DIV_ZERO: u8 = 2;

/// Trap code for out-of-range, NaN, or infinite checked casts.
pub const TRAP_CAST: u8 = 3;

/// Trap code for a failed `requires` / `ensures` contract clause.
pub const TRAP_CONTRACT: u8 = 4;

/// Trap code for an out-of-bounds array / view index (PLC Structured Text fault code 5).
pub const TRAP_BOUNDS: u8 = 5;

/// Trap code for a failed `assert` / `assertEq` (PLC Structured Text fault code 6).
pub const TRAP_ASSERT: u8 = 6;

/// `true` for every `TRAP_*` code a [`MirStmt::TrapIf`] may carry.
#[must_use]
pub const fn is_trap_code(code: u8) -> bool {
    matches!(code, TRAP_OVERFLOW | TRAP_DIV_ZERO | TRAP_CAST | TRAP_CONTRACT | TRAP_BOUNDS | TRAP_ASSERT)
}

/// Errors raised while lowering or verifying a `SAL-MIR` module.
#[derive(Debug, Clone, PartialEq, Eq, Error)]
pub enum MirError {
    #[error("MIR lowering error in `{function}`: {message}")]
    Lower { function: String, message: String },
    #[error("entry function `{0}` not found")]
    EntryNotFound(String),
    #[error("ambiguous entry `{entry}`; specify one of: {}", candidates.join(", "))]
    EntryAmbiguous { entry: String, candidates: Vec<String> },
    #[error("aggregate layout error: {0}")]
    Layout(String),
    #[error("MIR verification error in `{scope}`: {message}")]
    Verify { scope: String, message: String },
}

/// Fully resolved `SAL-MIR` value type.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum MirType {
    Int(IntWidth),
    Float32,
    Float64,
    Decimal,
    Bool,
    String,
    Bytes,
    /// Opaque 64-bit runtime handle (`List`, `Map`, `Pool`, other generics).
    Handle,
    Unit,
    Record(String),
    Choice(String),
    /// Fixed-size by-reference array: `len` consecutive 8-byte-aligned element slots.
    Array(Box<MirType>, usize),
    /// Unique heap box `Own<T>`: a 64-bit `sal_rt_own_*` handle owning `T` packed into words.
    Own(Box<MirType>),
    /// Typed deterministic runtime container handle (`List`, `Map`, `Set`, `Queue`, `Pool`,
    /// `Id`) with its type arguments; elements are single 64-bit words (see `verify_mir`).
    Container(String, Vec<MirType>),
    /// Borrowed `Slice<T>` view: three words `{base, len, list}` (see [`ViewOp`]).
    Slice(Box<MirType>),
    /// Borrowed `StrSlice` view: three words `{string handle, start, len}`.
    StrSlice,
}

/// Machine storage class of a scalar [`MirType`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ScalarRepr {
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
}

/// Typed `SAL-MIR` expression.
#[derive(Debug, Clone, PartialEq)]
pub struct MirExpr {
    pub ty: MirType,
    pub kind: MirExprKind,
}

/// `SAL-MIR` expression forms. Arithmetic is always checked according to the operand type.
#[derive(Debug, Clone, PartialEq)]
pub enum MirExprKind {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    /// Exact base-10 `Decimal128` literal text (materialized through the runtime).
    DecLit(String),
    /// All-zero bits of `ty` (default return value on fallthrough).
    Zero,
    Local(String),
    Field { base: Box<MirExpr>, field: String },
    Unary { op: UnaryOp, operand: Box<MirExpr> },
    Binary { op: BinOp, lhs: Box<MirExpr>, rhs: Box<MirExpr> },
    /// Checked conversion of the operand into `ty`.
    Cast(Box<MirExpr>),
    Call { callee: String, args: Vec<MirArg> },
    /// C-ABI runtime builtin (`sal_rt_*`) taking and returning 64-bit words.
    Runtime { symbol: String, args: Vec<MirExpr>, check_error: bool },
    Record { name: String, fields: Vec<(String, MirExpr)> },
    Variant { choice: String, tag: i64, fields: Vec<(String, MirExpr)> },
    /// Fixed-size array literal `[e0, e1, ...]` of type `Array(elem, len)`.
    ArrayLit(Vec<MirExpr>),
    /// Bounds-checked element read (`Int64` / `Int32` / `UInt32` index; traps outside `0..len`).
    ArrayGet { array: Box<MirExpr>, index: Box<MirExpr> },
    /// `rotateLeft` / `rotateRight`; traps when `count` is outside `0..bit_width`.
    Rotate { left: bool, value: Box<MirExpr>, count: Box<MirExpr> },
    /// Total bit count on the operand's own representation, returning Int64.
    BitCount(BitCount, Box<MirExpr>),
    /// Fault-free two's-complement wrapping arithmetic (`wrappingAdd` / `Sub` / `Mul`).
    Wrapping { op: WrapOp, lhs: Box<MirExpr>, rhs: Box<MirExpr> },
    /// `own(v)`: move an owned `v` into a fresh box of type `Own(v.ty)`.
    OwnNew(Box<MirExpr>),
    /// `unbox(b)`: `take = false` peeks a borrowed box (the result borrows its children);
    /// `take = true` consumes an owned box, detaching its children into the result.
    Unbox { boxed: Box<MirExpr>, take: bool },
    /// Deep copy of a borrowed owning value (every reachable `Own` box is cloned).
    DeepClone(Box<MirExpr>),
    /// Zero-allocation `Slice` / `StrSlice` operation (bounds violations trap).
    View { op: ViewOp, args: Vec<MirExpr> },
    /// Pure float intrinsic (`f32Sqrt`, `f64Pow`, `gpuSampleR`) over operands of type `ty`.
    FloatMath { op: FloatOp, args: Vec<MirExpr> },
}

impl MirExpr {
    #[must_use]
    pub const fn new(ty: MirType, kind: MirExprKind) -> Self {
        Self { ty, kind }
    }
}

/// Call argument: a by-value expression or an `edit` place passed by address.
#[derive(Debug, Clone, PartialEq)]
pub enum MirArg {
    Value(MirExpr),
    Place(MirPlace),
}

/// Assignable place rooted at a local: `x`, `x.a`, `x.a.b`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirPlace {
    pub local: String,
    pub fields: Vec<String>,
    pub ty: MirType,
}

/// Structured `SAL-MIR` statement.
#[derive(Debug, Clone, PartialEq)]
pub enum MirStmt {
    Let { name: String, ty: MirType, value: MirExpr },
    Assign { place: MirPlace, value: MirExpr },
    If { cond: MirExpr, then_body: Vec<MirStmt>, else_body: Vec<MirStmt> },
    While { cond: MirExpr, body: Vec<MirStmt> },
    /// `for var in start..end`: bounds evaluated once; `continue` always steps `var`.
    ForRange { var: String, ty: MirType, start: MirExpr, end: MirExpr, body: Vec<MirStmt> },
    /// Exit the innermost `While` / `ForRange`.
    Break,
    /// Continue the innermost `While` (re-test) / `ForRange` (step, then re-test).
    Continue,
    /// Bounds-checked `arraySet` or `sliceSet` (the place type selects the bounds site).
    ArraySet { place: MirPlace, index: MirExpr, value: MirExpr },
    Match { scrutinee: MirExpr, arms: Vec<MirArm> },
    /// Trap with `code` (see `TRAP_*`) when `cond` is true.
    TrapIf { cond: MirExpr, code: u8 },
    Return(Option<MirExpr>),
    Expr(MirExpr),
    /// Free every `Own` box owned by the value at `place`, then zero it (idempotent).
    Drop(MirPlace),
}

#[derive(Debug, Clone, PartialEq)]
pub struct MirArm {
    pub pattern: MirPattern,
    pub body: Vec<MirStmt>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MirPattern {
    Wildcard,
    Variant { name: String, tag: i64, bindings: Vec<MirBinding> },
    Int(i128),
    Bool(bool),
}

/// Variant payload field copied into a fresh local when its arm is entered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirBinding {
    pub local: String,
    pub field: String,
    pub ty: MirType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirParam {
    pub name: String,
    pub ty: MirType,
    pub mode: ParamMode,
}

/// Frame-scoped `Decimal128` handle release policy (matches the Cranelift backends).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MirDecFrame { Skip, ReleaseAll, KeepReturn }

#[derive(Debug, Clone, PartialEq)]
pub struct MirFunction {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirType,
    /// `effects none`.
    pub pure: bool,
    pub body: Vec<MirStmt>,
    pub dec_frame: MirDecFrame,
    /// `edit` parameters whose decimals must survive this frame's release.
    pub keep_decimals: Vec<String>,
    /// Who made it, and whether its object symbol is exported (see [`origin`]).
    pub origin: MirFnOrigin,
    pub linkage: MirLinkage,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirExtern {
    pub name: String,
    pub params: Vec<MirParam>,
    pub ret: MirType,
}

/// Field with its byte offset in the shared naturally aligned aggregate layout.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirField {
    pub name: String,
    pub ty: MirType,
    pub offset: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirRecord {
    pub name: String,
    pub fields: Vec<MirField>,
    pub size: u32,
    /// Byte alignment (the largest field alignment); `size` is a non-zero multiple of it.
    pub align: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirVariant {
    pub name: String,
    pub tag: i64,
    pub fields: Vec<MirField>,
}

/// Tagged union: an unsigned `tag_bytes`-wide tag at offset 0, payload fields after it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MirChoice {
    pub name: String,
    pub variants: Vec<MirVariant>,
    pub size: u32,
    pub align: u32,
    /// Width of the in-memory tag (1, 2, 4 or 8); tag values zero-extend to `i64` on load.
    pub tag_bytes: u32,
    /// Declared by the program, or a built-in `Option` / `Result` / closure family.
    pub origin: MirChoiceOrigin,
}

impl MirChoice {
    /// Integer storage class of the in-memory tag.
    #[must_use]
    pub const fn tag_repr(&self) -> ScalarRepr {
        match self.tag_bytes {
            1 => ScalarRepr::I8,
            2 => ScalarRepr::I16,
            4 => ScalarRepr::I32,
            _ => ScalarRepr::I64,
        }
    }
}

/// A whole lowered SAL module (`excl_cow`: certified `Exclusive` boxes, see [`crate::excl_cow`]).
#[derive(Debug, Clone, PartialEq, Default)]
pub struct MirModule {
    pub units: BTreeMap<String, MirType>,
    pub records: BTreeMap<String, MirRecord>,
    pub choices: BTreeMap<String, MirChoice>,
    pub externs: Vec<MirExtern>,
    pub functions: Vec<MirFunction>,
    /// `Secret<T>` qualifiers recorded by lowering (empty without secrets), see [`secret_scrub::drop_scrub`].
    pub scrubs: secret_scrub::ScrubTable,
    pub excl_cow: crate::excl_cow::ExclCow,
}

// @sace-calls lower_module_to_mir_spanned
/// Lower a checked SAL module into `SAL-MIR`, verifying before and after optimization.
///
/// The module is namespace-resolved and then monomorphized ([`crate::monomorphize_module`])
/// before lowering, so generic programs lower like their concrete instances.
///
/// With `entry_filter = Some(entries)`, only functions transitively reachable from `entries`
/// (through bodies and contracts), the externs they call, and the records/choices they
/// mention are kept.
/// Every function and choice records its typed origin, and every function its export linkage
/// (see [`origin`]).
///
/// # Errors
/// Returns [`MirError`] if lowering, tree-shaking, or structural verification fails.
pub fn lower_module_to_mir(module: &Module, entry_filter: Option<&[&str]>) -> Result<MirModule, MirError> {
    lower::lower_module_to_mir_spanned(module, entry_filter, None, true)
}

/// Name prefix of the synthetic `SAL-MIR` function lowered for the `i`-th `test` item.
pub const MIR_TEST_FN_PREFIX: &str = "__sal_test#";

// @sace-calls resolve_module
// @sace-calls lower_module_to_mir
/// Lower every `test` item as a zero-parameter `Unit` function named `{MIR_TEST_FN_PREFIX}{i}`
/// (declaration order), tree-shaken to the tests and their transitive callees.
///
/// Returns the module and the qualified test names: `names[i]` is the test lowered as function
/// `{MIR_TEST_FN_PREFIX}{i}`. A failing `assert` / `assertEq` traps with [`TRAP_ASSERT`].
///
/// # Errors
/// Returns [`MirError`] if monomorphization, lowering, or verification fails.
pub fn lower_test_fns_to_mir(module: &Module) -> Result<(MirModule, Vec<String>), MirError> {
    // Resolve namespaces once without pre-monomorphizing so `lower_module_to_mir` sees the real
    // user declarations and classifies synthesized `Option`/`Result` choices as built-in (for FFI).
    let resolved = sal_core::checker::resolve_module(module);
    let mut names = Vec::new();
    let mut items = Vec::with_capacity(resolved.items.len());
    for item in resolved.items {
        if let Item::Test(test) = item {
            let mut decl = test.as_fn();
            decl.sig.name = format!("{MIR_TEST_FN_PREFIX}{}", names.len());
            decl.sig.namespace.clear();
            names.push(test.name);
            items.push(Item::Fn(decl));
        } else {
            items.push(item);
        }
    }
    let entries: Vec<String> = (0..names.len()).map(|i| format!("{MIR_TEST_FN_PREFIX}{i}")).collect();
    let roots: Vec<&str> = entries.iter().map(String::as_str).collect();
    let mir = lower_module_to_mir(&Module { items }, Some(&roots))?;
    Ok((mir, names))
}

/// MIR evaluates each range invariant into a reserved local followed by its trap.
/// Execute that prefix before testing the bound, including on an empty range.
#[must_use]
pub fn for_head(body: &[MirStmt]) -> (&[MirStmt], &[MirStmt]) {
    let end = body.windows(2).rposition(|pair| matches!(pair,
        [MirStmt::Let { name, .. }, MirStmt::TrapIf { .. }] if name.starts_with("$spec.invariant")
    )).map_or(0, |i| i + 2);
    body.split_at(end)
}

/// Total counts on an integer's fixed-width bit pattern, returning Int.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BitCount {
    Ones,
    Leading,
    Trailing,
}

/// Fault-free wrapping integer arithmetic operator.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WrapOp {
    Add,
    Sub,
    Mul,
}

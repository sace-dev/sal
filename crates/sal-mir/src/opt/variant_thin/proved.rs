//! The variant facts of [`super`]: which single variant a certified `ensures` clause proves a
//! function always returns ([`ensures_variant`]), recorded per function on
//! [`crate::elide::Elided::variants`] for current, certified-only facts.
//!
//! Only these exact clause shapes count, and only while no user function, extern or parameter
//! can shadow the built-in test; anything else proves no variant, fail-closed.

use crate::mir::MirChoiceOrigin;
use sal_core::ast::{Expr, FnDecl, Item, Module, UnaryOp};

/// The single variant a certified `ensures` clause proves a function always returns.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ProvedVariant {
    /// `ensures isOk(result)`: a `Result<T, E>` function never returns `Err`.
    Ok,
    /// `ensures isSome(result)`: an `Option<T>` function never returns `None`.
    Some,
}

impl ProvedVariant {
    /// Name of the variant in its built-in family (`<choice>__Ok`, `<choice>__Some`).
    #[must_use]
    pub const fn variant(self) -> &'static str {
        match self {
            Self::Ok => "Ok",
            Self::Some => "Some",
        }
    }

    /// The built-in choice family the variant belongs to.
    #[must_use]
    pub const fn origin(self) -> MirChoiceOrigin {
        match self {
            Self::Ok => MirChoiceOrigin::Result,
            Self::Some => MirChoiceOrigin::Option,
        }
    }

    // @sace-calls variant
    /// The variant `name` of the built-in choice `choice` (spelled `<choice>__<variant>`) is
    /// exactly this one.
    #[must_use]
    pub fn names(self, choice: &str, name: &str) -> bool {
        name.strip_prefix(choice).and_then(|rest| rest.strip_prefix("__")) == Some(self.variant())
    }
}

/// `true` when `e` is the bare `result` of an `ensures` clause.
fn is_result(e: &Expr) -> bool {
    matches!(e, Expr::Var(name, _) if name == "result")
}

// @sace-calls is_result
/// The variant test `method` applies to `arg` (`isOk(result)` or `result.isOk()`), as
/// `(variant, positive)`: `isOk` / `isSome` hold for the variant, `isErr` / `isNone` against it.
fn variant_test(method: &str, arg: &Expr) -> Option<(ProvedVariant, bool)> {
    if !is_result(arg) {
        return None;
    }
    match method {
        "isOk" => Some((ProvedVariant::Ok, true)),
        "isErr" => Some((ProvedVariant::Ok, false)),
        "isSome" => Some((ProvedVariant::Some, true)),
        "isNone" => Some((ProvedVariant::Some, false)),
        _ => None,
    }
}

/// The built-in variant tests [`ensures_variant`] reads.
const VARIANT_TESTS: [&str; 4] = ["isOk", "isErr", "isSome", "isNone"];

/// `true` when a user function or extern anywhere in `module` (any namespace: a superset of the
/// root and `decl`'s own namespace), or a parameter of `decl`, is named like a built-in variant
/// test, so `isOk(result)` in `decl`'s contracts may call user code instead of the built-in.
fn variant_tests_shadowed(module: &Module, decl: &FnDecl) -> bool {
    let test = |n: &str| VARIANT_TESTS.iter().any(|t| n.rsplit(['.', ':']).next() == Some(*t));
    decl.sig.params.iter().any(|p| test(&p.name))
        || module.items.iter().any(|i| match i {
            Item::Fn(f) => test(&f.sig.name),
            Item::ExternFn(sig) => test(&sig.name),
            _ => false,
        })
}

// @sace-calls variant_test
// @sace-calls variant_tests_shadowed
/// `Some(v)` when the `ensures` clause `e` of `decl` (in `module`) states exactly "`result` is
/// variant `v`": `isOk(result)`, `result.isOk()`, `not isErr(result)`, `not result.isErr()`, and
/// the same four `Option` forms with `isSome` / `isNone`. Anything else (a conjunction, an
/// implication, another operand, or a user function, extern or parameter that may shadow the
/// built-in test) proves no variant here, fail-closed.
#[must_use]
pub fn ensures_variant(e: &Expr, module: &Module, decl: &FnDecl) -> Option<ProvedVariant> {
    if variant_tests_shadowed(module, decl) {
        return None;
    }
    let (expr, negated) = match e {
        Expr::Unary { op: UnaryOp::Not, expr, .. } => (expr.as_ref(), true),
        other => (other, false),
    };
    let test = match expr {
        Expr::Call { callee, args, type_args, .. } if type_args.is_empty() => match args.as_slice() {
            [arg] if arg.name.is_none() => variant_test(callee, &arg.expr),
            _ => None,
        },
        Expr::MethodCall { receiver, method, args, .. } if args.is_empty() => variant_test(method, receiver),
        _ => None,
    };
    test.and_then(|(v, positive)| (positive != negated).then_some(v))
}

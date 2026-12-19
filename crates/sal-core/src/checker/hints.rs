//! Actionable `rustc`-style hints, in valid SAL syntax, for linearity (`must`), `Secret<T>`
//! information-flow and effect diagnostics.
//!
//! Every hint names only forms the checker accepts: a `match` on a linear local consumes it,
//! `take` moves a value into a `take` parameter, `try` applies to the producing call itself, and
//! `stdlib::crypto::secretEq` is the constant-time `Secret<Bytes>` comparison (SAL has no
//! implicit declassification).

use super::SymbolTable;
use crate::ast::{EffectSet, TypeExpr};
use crate::builtins::effects::SECRET_SINK_EFFECTS;

/// The constant-time, public-`Bool` comparison of two `Secret<Bytes>` values.
const SECRET_EQ: &str = "`stdlib::crypto::secretEq(a, b)`";

/// The consuming `match` over a linear `Result` / `Option` local `name`, or `None`.
fn match_form(name: &str, ty: &TypeExpr) -> Option<String> {
    let TypeExpr::Generic { name: head, .. } = ty else { return None };
    let arms = match head.as_str() {
        "Result" => "`case Ok(v)` ... `case Err(e)` ...",
        "Option" => "`case Some(v)` ... `case None` ...",
        _ => return None,
    };
    Some(format!("`match {name}` then {arms} `end` (a `match` on a linear local consumes it)"))
}

/// The moves that discharge a linear local `name`.
fn move_forms(name: &str) -> String {
    format!("pass it to a `take` parameter (`f(take {name})`) or `return {name}`")
}

/// How to consume the linear local `name: ty` before its scope ends.
pub(super) fn consume_hint(name: &str, ty: &TypeExpr) -> String {
    if name.starts_with('$') {
        return "bind the linear field to a name instead of `_` and consume that binding".to_string();
    }
    match match_form(name, ty) {
        Some(m) => format!(
            "consume `{name}` with {m}, or {}; to propagate the error apply `try` to the producing call itself (`let v = try f(...)`)",
            move_forms(name)
        ),
        None => format!("consume `{name}`: {}", move_forms(name)),
    }
}

/// A linear local read, copied or inspected (`isErr`, `isOk`, ...) without being consumed.
pub(super) fn linear_read_hint(name: &str, ty: &TypeExpr) -> String {
    match match_form(name, ty) {
        Some(m) => format!(
            "a linear `{ty}` cannot be inspected in place (`isOk` / `isErr` / `isSome` / `unwrapOr` and copies only read it): use {m} to consume it and bind the payload, or {}",
            move_forms(name)
        ),
        None => format!("move `{name}` instead of copying it: {}; read scalar fields (`{name}.field`) before the move", move_forms(name)),
    }
}

/// A linear local consumed on only some branches of an `if` (`kw == "if"`) or `match`.
pub(super) fn one_branch_hint(name: &str, kw: &str) -> String {
    let branch = if kw == "if" { "branch" } else { "arm" };
    format!(
        "consume `{name}` on every {branch} of the `{kw}` (`f(take {name})` or `return {name}` in each), or consume it once after the `{kw}`"
    )
}

/// A binding that would shadow the unconsumed linear local `name: ty`.
pub(super) fn shadow_hint(name: &str, ty: &TypeExpr) -> String {
    format!("{} before rebinding, or give the new binding a different name", consume_hint(name, ty))
}

/// A record pattern that ignores (`_`) the linear field `field`.
pub(super) fn ignore_field_hint(field: &str) -> String {
    format!("bind the field instead of `_` (`{field}: x`) and consume `x` (`f(take x)` or `return x`)")
}

/// A copied linear field `field` of record `record`.
pub(super) fn copy_field_hint(record: &str, field: &str) -> String {
    format!("destructure the owner with `take` (`let {record}({field}: x, ...) = take r`) and consume `x`")
}

/// A fresh linear rvalue of type `ty` discarded outside a consuming sink.
pub(super) fn discard_hint(ty: &TypeExpr) -> String {
    match match_form("r", ty) {
        Some(m) => format!("bind it first (`let r = ...`) and consume it with {m}, or propagate the error with `let v = try ...`"),
        None => "bind it first (`let r = ...`) and consume it with `f(take r)` or `return r`, or pass the call directly to a `take` parameter".to_string(),
    }
}

/// `Secret<T>` data passed to a function with an information-flow sink effect.
pub(super) fn secret_sink_hint() -> String {
    format!(
        "SAL never declassifies implicitly: keep `Secret<T>` values away from functions with `effects [{}]`, hand them only to sink-free code (e.g. the `stdlib::crypto` primitives), and send a public result instead (e.g. the `Bool` of {SECRET_EQ})",
        SECRET_SINK_EFFECTS.join(", ")
    )
}

/// `==` / `!=` / `assertEq` over secret-containing values.
pub(super) fn secret_compare_hint() -> String {
    format!("comparing secrets with `==` is not constant time and leaks them: compare `Secret<Bytes>` values with {SECRET_EQ} (constant time, returns a public `Bool`)")
}

/// A branch condition of type `ty` that is a `Secret<_>`, or `None`.
pub(super) fn secret_cond_hint(ty: &TypeExpr) -> Option<String> {
    matches!(ty, TypeExpr::Generic { name, .. } if name == "Secret").then(|| {
        format!("branching on `{ty}` leaks it through control flow and timing, and SAL never declassifies implicitly: derive a public `Bool` with a constant-time check such as {SECRET_EQ} and branch on that")
    })
}

/// A secret-containing `actual` flowing where the public type `expected` is required, or `None`.
pub(super) fn secret_downgrade_hint(table: &SymbolTable, actual: &TypeExpr, expected: &TypeExpr) -> Option<String> {
    (table.contains_secret(actual) && !table.contains_secret(expected)).then(|| {
        format!("`{actual}` never converts implicitly to `{expected}`: keep it secret by declaring `{actual}` (wrap public values with `secret(x)`), or produce a public result with a constant-time check such as {SECRET_EQ}")
    })
}

/// The effects of `callee` that `caller` does not declare.
pub(super) fn missing_effects(caller: &EffectSet, callee: &EffectSet) -> EffectSet {
    EffectSet { effects: callee.effects.difference(&caller.effects).cloned().collect() }
}

/// How `caller` (declaring `declared`) can make a call that needs the effects `missing`.
pub(super) fn effects_hint(caller: &str, declared: &EffectSet, missing: &EffectSet) -> String {
    let all = EffectSet { effects: declared.effects.union(&missing.effects).cloned().collect() };
    let stays = if declared.is_pure() { "a pure".to_string() } else { format!("an `effects {declared}`") };
    format!("declare `effects {all}` on `{caller}` (adding `effects {missing}`), or extract the effectful call out of `{caller}` so it stays {stays} helper")
}

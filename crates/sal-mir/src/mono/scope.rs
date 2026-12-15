//! Lexical scopes of one function body being rewritten.
//!
//! Every name in scope is either a typed local or a statically known closure (Mode A, see
//! `closures_spec` and `closures_let`), held in one stack of scopes: a parameter, `let`, loop
//! variable or pattern binding shadows a known closure of the same name (and a known closure
//! bound later shadows a local), and both end with their block, so a shadowed `cb` is never
//! called or captured through its old binding. Also: fresh synthesized locals and the nesting
//! guard.

use super::MonoResult;
use super::closures::Bound;
use super::expr::FnCx;
use sal_core::ast::TypeExpr;
use std::collections::{BTreeMap, BTreeSet};

/// Combined statement / expression nesting limit (the checker caps expressions at 128).
const MAX_DEPTH: usize = 256;

/// What one name in scope denotes.
#[derive(Debug, Clone)]
pub(crate) enum Slot {
    /// A local of this concrete source type, and the SSA/AST name emitted for it.
    Local { ty: TypeExpr, emitted: String },
    /// A statically known closure: a call is a direct call of its lifted function.
    Known(Bound),
}

impl FnCx<'_> {
    /// Never hand out any of `names` (the user's own `__sal_` identifiers) from [`Self::fresh`].
    pub(crate) fn reserve(&mut self, names: BTreeSet<String>) {
        self.taken.extend(names);
    }

    /// The innermost binding of `name`.
    fn slot(&self, name: &str) -> Option<&Slot> {
        self.scopes.iter().rev().find_map(|scope| scope.get(name))
    }

    /// Binds the local `name` in the innermost scope (shadowing a known closure).
    pub(crate) fn bind(&mut self, name: &str, ty: TypeExpr) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Slot::Local { ty, emitted: name.to_string() });
        }
    }

    /// True when a statically known closure in scope passes the local emitted as `emitted`
    /// to its lifted function at each call (`closures_let`).
    fn pinned(&self, emitted: &str) -> bool {
        self.scopes.iter().flat_map(BTreeMap::values).any(|s| matches!(s, Slot::Known(b) if b.args.iter().any(|a| a == emitted)))
    }

    /// Binds a `let`/`for`/pattern local, alpha-renaming it if an enclosing `defer` is live
    /// so later `defer` splicing never resolves an outer name to the shadowing binding, or if
    /// it shadows a local a known closure captures (its static calls keep naming the outer one).
    // @sace-calls has_any_defer
    // @sace-calls local_binding
    // @sace-calls pinned
    // @sace-calls slot
    // @sace-calls fresh
    pub(crate) fn bind_local(&mut self, name: &str, ty: TypeExpr) -> String {
        let pinned = self.local_binding(name).is_some_and(|(e, _)| self.pinned(&e));
        let emitted = if pinned || (self.has_any_defer() && self.slot(name).is_some()) { self.fresh() } else { name.to_string() };
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Slot::Local { ty, emitted: emitted.clone() });
        }
        emitted
    }

    /// Binds `name` to a statically known closure in the innermost scope.
    pub(crate) fn bind_known(&mut self, name: &str, bound: Bound) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), Slot::Known(bound));
        }
    }

    /// The emitted name and concrete type of `name` when its innermost binding is a local.
    // @sace-calls slot
    pub(crate) fn local_binding(&self, name: &str) -> Option<(String, TypeExpr)> {
        match self.slot(name) {
            Some(Slot::Local { ty, emitted }) => Some((emitted.clone(), ty.clone())),
            _ => None,
        }
    }

    /// The type of `name` when its innermost binding is a local.
    // @sace-calls local_binding
    pub(crate) fn local(&self, name: &str) -> Option<TypeExpr> {
        self.local_binding(name).map(|(_, ty)| ty)
    }

    /// The closure `name` denotes when its innermost binding is a known closure.
    // @sace-calls slot
    pub(crate) fn known_bound(&self, name: &str) -> Option<Bound> {
        match self.slot(name) {
            Some(Slot::Known(bound)) => Some(bound.clone()),
            _ => None,
        }
    }

    // @sace-calls new
    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
        self.defers.push(Vec::new());
    }

    pub(crate) fn pop_scope(&mut self) {
        self.scopes.pop();
        self.defers.pop();
    }

    /// A fresh local name (the `__sal_` prefix is reserved for synthesized code) that is neither
    /// in scope nor written anywhere in the user's function, so it can never capture a user name.
    // @sace-calls slot
    pub(crate) fn fresh(&mut self) -> String {
        loop {
            self.fresh += 1;
            let name = format!("__sal_v{}", self.fresh);
            if !self.taken.contains(&name) && self.slot(&name).is_none() {
                return name;
            }
        }
    }

    /// Enters one nesting level, failing cleanly on pathological depth.
    // @sace-calls err
    pub(crate) fn enter(&mut self) -> MonoResult<()> {
        if self.depth >= MAX_DEPTH {
            return Err(self.err(format!("nesting deeper than {MAX_DEPTH} levels")));
        }
        self.depth += 1;
        Ok(())
    }

    pub(crate) fn leave(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }
}

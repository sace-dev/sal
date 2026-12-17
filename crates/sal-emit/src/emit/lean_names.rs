//! Lean 4 identifiers for `sal emit lean`: reserved-word escaping with `«»`, qualified names,
//! and the per-function variable naming (parameters keep their SAL names, locals are `v<n>`,
//! emitter temporaries are `w<n>`, so the three never collide).

#![forbid(unsafe_code)]

use sal_mir::fir::{FirBind, FirModule, FirType, FirVar};
use std::collections::{BTreeMap, BTreeSet};
use std::ops::Deref;

/// The namespace component (relative to the module namespace) of every generated proof
/// declaration: theorems and the per-site goal functions. `$` is no SAL identifier character,
/// so no user declaration can take, collide with or shadow one of these names.
pub const LEAN_PROOF_NS: &str = "$SalProof";

/// A module being emitted and the Lean namespace its declarations live in. References to module
/// declarations are absolute (`_root_.<ns>.<name>`, [`lean_ref`]): Lean resolves a relative name
/// from the innermost enclosing namespace out, so inside `def a.f` a relative `a.g` would mean a
/// user's `a::a::g` instead of `a::g`.
pub(super) struct LeanFir<'a> {
    pub(super) fir: &'a FirModule,
    pub(super) ns: &'a str,
}

impl Deref for LeanFir<'_> {
    type Target = FirModule;

    fn deref(&self) -> &FirModule {
        self.fir
    }
}

/// The absolute reference to module declaration `raw` (a SAL name, or a generated one).
// @sace-calls lean_decl_name
#[must_use]
pub(super) fn lean_ref(fir: &LeanFir<'_>, raw: &str) -> String {
    format!("_root_.{}.{}", fir.ns, lean_decl_name(raw))
}

/// The name (relative to the module namespace) of the generated proof declaration `suffix` of
/// `raw` (`«$SalProof».<raw>.<suffix>`; just `«$SalProof».<raw>` for an empty suffix). A
/// synthesized goal function already lives under [`LEAN_PROOF_NS`] and is not prefixed twice.
// @sace-calls lean_decl_name
// @sace-calls lean_ident
#[must_use]
pub fn lean_proof_name(raw: &str, suffix: &str) -> String {
    let base = lean_decl_name(raw);
    let base = if raw.split("::").next() == Some(LEAN_PROOF_NS) { base } else { format!("{}.{base}", lean_ident(LEAN_PROOF_NS)) };
    if suffix.is_empty() { base } else { format!("{base}.{suffix}") }
}

/// Lean 4 keywords and core names a SAL identifier must not shadow verbatim.
const LEAN_RESERVED: &[&str] = &[
    "at", "by", "calc", "class", "def", "deriving", "do", "else", "end", "example", "exists", "export",
    "extends", "false", "for", "forall", "from", "fun", "have", "if", "import", "in", "inductive", "infix",
    "infixl", "infixr", "instance", "lemma", "let", "local", "macro", "match", "mut", "mutual", "namespace",
    "notation", "noncomputable", "open", "partial", "postfix", "prefix", "private", "Prop", "protected",
    "return", "section", "show", "Sort", "sorry", "structure", "suffices", "syntax", "then", "theorem", "true",
    "try", "Type", "universe", "unless", "unsafe", "variable", "where", "with", "mk", "default", "decide",
];

/// `true` for a plain Lean identifier component that needs no escaping.
fn lean_plain_ident(raw: &str) -> bool {
    let mut chars = raw.chars();
    let Some(first) = chars.next() else { return false };
    first.is_ascii_alphabetic()
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
        && !LEAN_RESERVED.contains(&raw)
}

/// One identifier component: verbatim when plain, otherwise `«raw»`.
#[must_use]
pub(super) fn lean_ident(raw: &str) -> String {
    if lean_plain_ident(raw) { raw.to_string() } else { format!("«{raw}»") }
}

/// A SAL (possibly `::`-qualified) declaration name as a dotted Lean name.
#[must_use]
pub(super) fn lean_decl_name(raw: &str) -> String {
    raw.split("::").map(lean_ident).collect::<Vec<_>>().join(".")
}

/// Per-function names and types of `FIR` variables.
#[derive(Debug, Default)]
pub(super) struct LeanVars {
    names: BTreeMap<FirVar, String>,
    types: BTreeMap<FirVar, FirType>,
    used: BTreeSet<String>,
    next_temp: u32,
    /// The structurally recursive function being defined (see `lean_adt`).
    this: Option<String>,
}

/// Binds a parameter under its SAL name (deduplicated).
pub(super) fn lean_bind_param(vars: &mut LeanVars, b: &FirBind) -> String {
    let mut name = if b.hint.is_empty() { format!("$p{}", b.var.0) } else { b.hint.clone() };
    while vars.used.contains(&name) {
        name.push('_');
    }
    let ident = lean_ident(&name);
    vars.used.insert(name);
    vars.names.insert(b.var, ident.clone());
    vars.types.insert(b.var, b.ty.clone());
    ident
}

/// Binds `raw`, the structurally recursive function being defined, as its own local.
pub(super) fn lean_bind_self(vars: &mut LeanVars, raw: &str) {
    vars.this = Some(raw.to_string());
}

/// The reference to function `raw` from a body: absolute ([`lean_ref`]), except the recursive
/// function being defined, which is the declaration's local (no `_root_` name exists yet).
// @sace-calls lean_decl_name
// @sace-calls lean_ref
pub(super) fn lean_callee_ref(fir: &LeanFir<'_>, vars: &LeanVars, raw: &str) -> String {
    if vars.this.as_deref() == Some(raw) { lean_decl_name(raw) } else { lean_ref(fir, raw) }
}

/// Binds a local as `«$v<n>»`.
pub(super) fn lean_bind_local(vars: &mut LeanVars, b: &FirBind) -> String {
    let name = format!("«$v{}»", b.var.0);
    vars.names.insert(b.var, name.clone());
    vars.types.insert(b.var, b.ty.clone());
    name
}

/// A fresh emitter temporary `«$w<n>»`.
pub(super) fn lean_temp(vars: &mut LeanVars) -> String {
    vars.next_temp += 1;
    format!("«$w{}»", vars.next_temp)
}

/// The Lean name of a bound variable (`«$v<n>»` if it was never bound).
#[must_use]
pub(super) fn lean_var_name(vars: &LeanVars, v: FirVar) -> String {
    vars.names.get(&v).cloned().unwrap_or_else(|| format!("«$v{}»", v.0))
}

/// The `FIR` type of a bound variable.
#[must_use]
pub(super) fn lean_var_type(vars: &LeanVars, v: FirVar) -> Option<&FirType> {
    vars.types.get(&v)
}

#[cfg(test)]
mod tests {
    use super::{LEAN_PROOF_NS, lean_decl_name, lean_ident, lean_proof_name};

    #[test]
    fn reserved_and_odd_identifiers_are_escaped() {
        assert_eq!(lean_ident("rights"), "rights");
        assert_eq!(lean_ident("fun"), "«fun»");
        assert_eq!(lean_ident("__sal_eq_Rights"), "«__sal_eq_Rights»");
        assert_eq!(lean_decl_name("authz::rights::union"), "authz.rights.union");
    }

    #[test]
    fn proof_names_live_under_the_unforgeable_namespace_once() {
        assert_eq!(lean_proof_name("work", "noFault"), "«$SalProof».work.noFault");
        assert_eq!(lean_proof_name("a::b", "ensures_0_holds"), "«$SalProof».a.b.ensures_0_holds");
        assert_eq!(lean_proof_name("law", ""), "«$SalProof».law");
        let synth = format!("{LEAN_PROOF_NS}::f::$sal_site3");
        assert_eq!(lean_proof_name(&synth, "noFault"), "«$SalProof».f.«$sal_site3».noFault");
    }
}

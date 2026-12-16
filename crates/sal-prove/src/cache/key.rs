//! Proof-cache keys: an exact, canonical SHA-256 of everything a verdict depends on.
//!
//! The key of an owner (function or law) hashes, as tagged length-prefixed fields (never a
//! `Debug` rendering): a domain separator, the key schema and encoder version, the canonical
//! `FIR` of the owner (its `requires` / `ensures` and the records / choices it reaches), then the
//! sorted transitive callee set, then the solver identity (engines, versions and logics; never
//! timeouts, threads or seeds), then the prover build ([`prover_build_id`]: crate version, Tier 0,
//! replay and encoder versions). `sal prove` also binds the SHA-256 of the Lean `SalRt` prelude
//! ([`lean_prelude_id`]) into the solver identity, so a soundness fix or prelude change never
//! reuses a stale verdict.
//!
//! A *shallow* key covers what Tier 0 and the SMT encoding read: a callee with a contract is
//! opaque (only its contract `FIR` is hashed), a contract-free callee is transparent (its full
//! `FIR`), and every function a clause calls is a spec helper (its full `FIR`). A *deep* key
//! hashes every transitive callee in full: refutations (replayed on callee bodies) and Lean
//! kernel proofs (over the whole extraction) live under it.

use crate::replay::REPLAY_VERSION;
use crate::smt::ENCODER_VERSION;
use crate::tier0::TIER0_VERSION;
use sal_core::ast::LawProof;
use sal_mir::facts::fir_callees;
use sal_mir::fir::{FirExpr, FirFn, FirLit, FirModule, SitePart, print_fir_fn};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

/// Version of the key derivation (bumped whenever its inputs change).
pub const KEY_SCHEMA: &str = "sal-proof-key/2";

/// The prover build every key binds: `sal-prove` version, Tier 0, replay and encoder versions.
#[must_use]
pub fn prover_build_id() -> String {
    format!("sal-prove {} {TIER0_VERSION} {REPLAY_VERSION} {ENCODER_VERSION}", env!("CARGO_PKG_VERSION"))
}

/// The solver-identity part naming a Lean prelude by its SHA-256 (`lean-prelude[<hex>]`).
#[must_use]
pub fn lean_prelude_id(prelude: &str) -> String {
    let digest: [u8; 32] = Sha256::digest(prelude.as_bytes()).into();
    format!("lean-prelude[{}]", ProofKey(digest).hex())
}

/// A 32-byte proof-cache key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ProofKey(pub [u8; 32]);

impl ProofKey {
        /// Lower-case hex of the key.
    // @sace-calls encode_hex
    #[must_use]
    pub fn hex(&self) -> String {
        super::hmac::encode_hex(&self.0)
    }
}

/// The shallow and deep keys of one owner.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OwnerKeys {
    pub shallow: ProofKey,
    pub deep: ProofKey,
}

/// How a callee's `FIR` enters a key.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum KeyRole {
    /// Contract only (an opaque callee).
    Contract,
    /// Full `FIR` (a transparent callee).
    Body,
    /// Full `FIR` (called from a clause).
    Helper,
}

/// `f` with its body erased: only its signature, contract and contract sites remain.
fn key_contract_shell(f: &FirFn) -> FirFn {
    let mut s = f.clone();
    s.body = FirExpr::Lit(FirLit::Bool(true));
    s.sites.retain(|x| x.part != SitePart::Body);
    s
}

// @sace-calls fir_callees
// @sace-calls key_contract_shell
/// Every transitive callee text of `root` by role (`deep`: every callee in full).
fn key_closure(fir: &FirModule, root: &FirFn, deep: bool) -> BTreeMap<KeyRole, BTreeSet<String>> {
    let mut out: BTreeMap<KeyRole, BTreeSet<String>> = BTreeMap::new();
    let mut seen = BTreeSet::new();
    let mut work: Vec<(String, KeyRole)> = Vec::new();
    let push_calls = |f: &FirFn, body_role: Option<KeyRole>, work: &mut Vec<(String, KeyRole)>| {
        let mut body = Vec::new();
        if body_role.is_some() {
            fir_callees(&f.body, &mut body);
        }
        let mut clauses = Vec::new();
        for c in f.requires.iter().chain(&f.ensures) {
            fir_callees(&c.body, &mut clauses);
        }
        for g in body {
            let opaque = fir.fn_has_target_overrides(&g)
                || fir.function(&g).is_some_and(|h| !h.requires.is_empty() || !h.ensures.is_empty());
            work.push((g, if deep { KeyRole::Body } else if opaque { KeyRole::Contract } else { KeyRole::Body }));
        }
        work.extend(clauses.into_iter().map(|g| (g, KeyRole::Helper)));
    };
    push_calls(root, Some(KeyRole::Body), &mut work);
    while let Some((name, role)) = work.pop() {
        if !seen.insert((name.clone(), role)) {
            continue;
        }
        let Some(f) = fir.function(&name) else {
            out.entry(role).or_default().insert(format!("(missing {name})"));
            continue;
        };
        let text = if role == KeyRole::Contract { print_fir_fn(fir, &key_contract_shell(f)) } else { print_fir_fn(fir, f) };
        let tag = if fir.fn_has_target_overrides(&name) { "overrides\0" } else { "" };
        out.entry(role).or_default().insert(format!("{name}\0{tag}{text}"));
        push_calls(f, (role != KeyRole::Contract).then_some(role), &mut work);
    }
    out
}

/// Appends a tagged, length-prefixed field.
fn key_field(h: &mut Sha256, tag: u8, bytes: &[u8]) {
    h.update([tag]);
    h.update(u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(bytes);
}

// @sace-calls key_closure
// @sace-calls key_field
/// One key of `root` (printed as `head`) for `solver` and prover build `build`.
fn key_of(fir: &FirModule, root: &FirFn, head: &str, (solver, build): (&str, &str), deep: bool) -> ProofKey {
    let mut h = Sha256::new();
    key_field(&mut h, 0, b"SAL-PROOF\0");
    key_field(&mut h, 1, KEY_SCHEMA.as_bytes());
    key_field(&mut h, 2, ENCODER_VERSION.as_bytes());
    key_field(&mut h, 3, if deep { b"deep" } else { b"shallow" });
    key_field(&mut h, 4, format!("{head}{}", print_fir_fn(fir, root)).as_bytes());
    for (role, texts) in key_closure(fir, root, deep) {
        let tag = match role {
            KeyRole::Contract => 5,
            KeyRole::Body => 6,
            KeyRole::Helper => 7,
        };
        key_field(&mut h, tag, &u64::try_from(texts.len()).unwrap_or(u64::MAX).to_le_bytes());
        for t in texts {
            key_field(&mut h, tag, t.as_bytes());
        }
    }
    key_field(&mut h, 8, solver.as_bytes());
    key_field(&mut h, 9, build.as_bytes());
    ProofKey(h.finalize().into())
}

// @sace-calls owner_keys_in
// @sace-calls prover_build_id
/// The keys of function or law `owner` for solver identity `solver` under this prover build
/// (`None`: unknown owner).
#[must_use]
pub fn owner_keys(fir: &FirModule, owner: &str, solver: &str) -> Option<OwnerKeys> {
    owner_keys_in(fir, owner, solver, &prover_build_id())
}

// @sace-calls key_of
// @sace-calls as_fn_shell
/// [`owner_keys`] under prover build `build` (see [`prover_build_id`]).
#[must_use]
pub fn owner_keys_in(fir: &FirModule, owner: &str, solver: &str, build: &str) -> Option<OwnerKeys> {
    let (root, head) = match (fir.function(owner), fir.law(owner)) {
        (Some(f), _) => (f.clone(), String::from("(function)\n")),
        (None, Some(l)) => {
            let proof = match &l.proof {
                LawProof::Auto => "auto".to_string(),
                LawProof::Lean(t) => format!("lean {}:{t}", t.len()),
                LawProof::Tested => "tested".to_string(),
            };
            (l.as_fn_shell(), format!("(law {proof})\n"))
        }
        (None, None) => return None,
    };
    Some(OwnerKeys { shallow: key_of(fir, &root, &head, (solver, build), false), deep: key_of(fir, &root, &head, (solver, build), true) })
}

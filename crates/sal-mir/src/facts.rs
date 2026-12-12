//! Proved facts: which obligation sites of which functions a prover discharged, handed from
//! `sal prove --emit-facts` to `sal build --release --proofs` for runtime-check elision.
//!
//! Every function's facts carry the SHA-256 of its canonical `FIR` and the canonical `FIR` of
//! every function it transitively calls ([`fir_fn_hash`]). A backend recomputes the hash from
//! the module it compiles and ignores the facts of any function whose hash differs (stale
//! facts elide nothing). The text form is line-based:
//!
//! ```text
//! sal-proved-facts/1
//! fn <name> <hex fir hash>
//! site <id> certified|smt
//! ```

use crate::fir::{FirExpr, FirFn, FirModule, SiteId, print_fir_fn};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

/// Version of the facts format and hash.
pub const FACTS_SCHEMA: &str = "sal-proved-facts/1";

/// How a fact was established.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FactTrust {
    /// Lean kernel or Tier 0: elided with no opt-in.
    Certified,
    /// Certified cast safety plus a kernel proof that its operand fits UInt8.
    CertifiedByte,
    /// Two independent SMT solvers: elided only with `--elide=smt`.
    SmtChecked,
}

/// The facts of one function.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct FnFacts {
    pub fir_hash: [u8; 32],
    pub elide_sites: BTreeMap<SiteId, FactTrust>,
}

/// Facts for a module, by function name.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProvedFacts {
    pub schema: String,
    pub functions: BTreeMap<String, FnFacts>,
}

impl Default for ProvedFacts {
    fn default() -> Self {
        Self { schema: FACTS_SCHEMA.to_string(), functions: BTreeMap::new() }
    }
}

/// Every callee of `e` (`Call` and `Requires` targets), in first-occurrence order.
pub fn fir_callees(e: &FirExpr, out: &mut Vec<String>) {
    match e {
        FirExpr::Call { callee, args } | FirExpr::Requires { callee, args, .. } => {
            out.push(callee.clone());
            for a in args {
                fir_callees(a, out);
            }
        }
        FirExpr::Lit(_) | FirExpr::Var(_) | FirExpr::Default(_) => {}
        FirExpr::Let { value: a, body: b, .. } | FirExpr::With { base: a, value: b, .. } | FirExpr::Check { cond: a, then: b, .. } => {
            fir_callees(a, out);
            fir_callees(b, out);
        }
        FirExpr::Ite { cond, then_e, else_e } => {
            for x in [cond, then_e, else_e] {
                fir_callees(x, out);
            }
        }
        FirExpr::Match { scrutinee, arms } => {
            fir_callees(scrutinee, out);
            for a in arms {
                fir_callees(&a.body, out);
            }
        }
        FirExpr::Ctor { fields, .. } => {
            for (_, f) in fields {
                fir_callees(f, out);
            }
        }
        FirExpr::Field { base: x, .. } | FirExpr::Ret(x) => fir_callees(x, out),
        FirExpr::Tuple(xs) | FirExpr::Array(xs) | FirExpr::Prim { args: xs, .. } => {
            for x in xs {
                fir_callees(x, out);
            }
        }
        FirExpr::Forall { lo, hi, body, .. } | FirExpr::Exists { lo, hi, body, .. } => {
            for x in [lo, hi, body] { fir_callees(x, out); }
        }
        FirExpr::While { cond, invariants, decreases, body, init, .. } => {
            fir_callees(cond, out);
            for x in init.iter().chain(invariants).chain(decreases.as_deref()) { fir_callees(x, out); }
            fir_callees(body, out);
        }
        FirExpr::ForRange { start, end, init, body, invariants, .. } => {
            for x in invariants { fir_callees(x, out); }
            fir_callees(start, out);
            fir_callees(end, out);
            for x in init {
                fir_callees(x, out);
            }
            fir_callees(body, out);
        }
    }
}

/// Appends a tagged, length-prefixed field.
fn facts_field(h: &mut Sha256, tag: u8, bytes: &[u8]) {
    h.update([tag]);
    h.update(u64::try_from(bytes.len()).unwrap_or(u64::MAX).to_le_bytes());
    h.update(bytes);
}

// @sace-calls fir_callees
// @sace-calls facts_field
/// SHA-256 of `f`'s canonical `FIR` (contract, sites and reachable types included) and of
/// every function it transitively calls from its body or clauses.
#[must_use]
pub fn fir_fn_hash(fir: &FirModule, f: &FirFn) -> [u8; 32] {
    let mut calls = Vec::new();
    let mut seen = BTreeSet::new();
    let mut texts = BTreeSet::new();
    let push = |g: &FirFn, calls: &mut Vec<String>| {
        fir_callees(&g.body, calls);
        for c in g.requires.iter().chain(&g.ensures) {
            fir_callees(&c.body, calls);
        }
    };
    push(f, &mut calls);
    while let Some(name) = calls.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        match fir.function(&name) {
            Some(g) => {
                texts.insert(format!("{name}\0{}", print_fir_fn(fir, g)));
                push(g, &mut calls);
            }
            None => {
                texts.insert(format!("{name}\0(missing)"));
            }
        }
    }
    let mut h = Sha256::new();
    facts_field(&mut h, 0, b"SAL-FIR-FACT\0");
    facts_field(&mut h, 1, FACTS_SCHEMA.as_bytes());
    facts_field(&mut h, 2, print_fir_fn(fir, f).as_bytes());
    facts_field(&mut h, 3, &u64::try_from(texts.len()).unwrap_or(u64::MAX).to_le_bytes());
    for t in texts {
        facts_field(&mut h, 4, t.as_bytes());
    }
    h.finalize().into()
}

/// Parses 64 hex digits.
fn facts_unhex(s: &str) -> Option<[u8; 32]> {
    let bytes = s.as_bytes();
    if bytes.len() != 64 {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, pair) in bytes.chunks(2).enumerate() {
        out[i] = u8::from_str_radix(std::str::from_utf8(pair).ok()?, 16).ok()?;
    }
    Some(out)
}

impl ProvedFacts {
    /// The text form (see the module docs).
    #[must_use]
    pub fn to_text(&self) -> String {
        let mut out = format!("{}\n", self.schema);
        for (name, f) in &self.functions {
            let _ = write!(out, "fn {name} ");
            for b in f.fir_hash {
                let _ = write!(out, "{b:02x}");
            }
            out.push('\n');
            for (site, t) in &f.elide_sites {
                let _ = writeln!(out, "site {} {}", site.0, match t {
                    FactTrust::Certified => "certified",
                    FactTrust::CertifiedByte => "certified-byte",
                    FactTrust::SmtChecked => "smt",
                });
            }
        }
        out
    }

    // @sace-calls facts_unhex
    /// Parses the text form.
    ///
    /// # Errors
    /// A wrong schema line or any malformed line (with its line number).
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut lines = text.lines().enumerate();
        match lines.next() {
            Some((_, s)) if s == FACTS_SCHEMA => {}
            other => return Err(format!("not a `{FACTS_SCHEMA}` file (first line {:?})", other.map(|(_, s)| s))),
        }
        let mut out = Self::default();
        let mut current: Option<String> = None;
        for (n, line) in lines {
            let bad = || format!("line {}: malformed `{line}`", n + 1);
            let words: Vec<&str> = line.split(' ').collect();
            match words.as_slice() {
                ["fn", name, hash] => {
                    let fir_hash = facts_unhex(hash).ok_or_else(bad)?;
                    if out.functions.insert((*name).to_string(), FnFacts { fir_hash, elide_sites: BTreeMap::new() }).is_some() {
                        return Err(format!("line {}: duplicate function `{name}`", n + 1));
                    }
                    current = Some((*name).to_string());
                }
                ["site", id, trust] => {
                    let id = SiteId(id.parse().map_err(|_| bad())?);
                    let trust = match *trust {
                        "certified" => FactTrust::Certified,
                        "certified-byte" => FactTrust::CertifiedByte,
                        "smt" => FactTrust::SmtChecked,
                        _ => return Err(bad()),
                    };
                    let f = current.as_ref().and_then(|c| out.functions.get_mut(c)).ok_or_else(bad)?;
                    f.elide_sites.insert(id, trust);
                }
                [""] => {}
                _ => return Err(bad()),
            }
        }
        Ok(out)
    }
}

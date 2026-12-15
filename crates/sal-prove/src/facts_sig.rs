//! Authenticated facts files: what `sal prove --emit-facts` writes and `sal build --proofs`
//! accepts. A facts file elides runtime checks, so it must not be self-asserted: the whole
//! canonical payload (format version, every function name, `FIR` hash, proved site and its
//! trust level, then the prover build) is authenticated with HMAC-SHA256 under the per-user
//! proof-cache key ([`crate::cache::hmac`]) and a facts-only domain separator.
//!
//! ```text
//! sal-proved-facts/1
//! fn <name> <hex fir hash>
//! site <id> certified|smt
//! prover <prover build id>
//! mac <hex HMAC-SHA256(key, "SAL-FACTS-MAC\0" || every line above)>
//! ```
//!
//! Verification fails closed: a missing, malformed or wrong MAC, or facts from another prover
//! build, yields no facts at all. The in-memory [`ProvedFacts`] stays the trusted compiler API.

use crate::cache::hmac::{sign_mac_text, verify_mac_text};
use crate::cache::key::prover_build_id;
use sal_mir::facts::ProvedFacts;

/// Domain separator of facts MACs (distinct from proof-cache entry MACs).
const FACTS_MAC_DOMAIN: &[u8] = b"SAL-FACTS-MAC\0";

// @sace-calls sign_mac_text
// @sace-calls prover_build_id
/// The signed text of `facts` under `key`.
#[must_use]
pub fn sign_facts(facts: &ProvedFacts, key: &[u8; 32]) -> String {
    let body = format!("{}prover {}\n", facts.to_text(), prover_build_id());
    sign_mac_text(FACTS_MAC_DOMAIN, key, &body)
}

// @sace-calls verify_mac_text
// @sace-calls prover_build_id
/// The facts of a signed facts file, only when its MAC verifies under `key` and it was proved
/// by this prover build.
///
/// # Errors
/// Why the file is not trusted (unsigned, tampered, foreign key, other prover build, malformed).
pub fn verify_signed_facts(text: &str, key: &[u8; 32]) -> Result<ProvedFacts, String> {
    let body = verify_mac_text(FACTS_MAC_DOMAIN, Some(key), text)?;
    let (facts, prover_line) = body.strip_suffix('\n').and_then(|b| b.rsplit_once('\n')).ok_or("no `prover` line")?;
    let prover = prover_line.strip_prefix("prover ").ok_or("no `prover` line")?;
    let build = prover_build_id();
    if prover != build {
        return Err(format!("facts were proved by `{prover}`, this is `{build}`: re-run `sal prove --emit-facts`"));
    }
    ProvedFacts::parse(&format!("{facts}\n"))
}

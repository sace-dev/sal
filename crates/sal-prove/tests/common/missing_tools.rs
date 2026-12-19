//! Fail-closed guards for the external binaries integration tests verify against (`z3`,
//! `bitwuzla`, `lean`, `quint`, `naga`, `rustc`, `node`, `kotlinc`, `swiftc`, `iec2c`, ...).
//!
//! Shared by the `sal-prove`, `sal-emit` and `sal-cli` integration tests (the latter two via
//! `#[path]`). By default a test whose required binary is missing PANICS with an actionable
//! message, so a misconfigured CI box can never report green while silently skipping the
//! external check. A test skips (printing `SKIPPED (SAL_ALLOW_MISSING_TOOLS): ...`) only when
//! `SAL_ALLOW_MISSING_TOOLS` is a case-insensitive, comma-separated list naming the tool, or
//! contains `1`, `true` or `all`.

#![allow(dead_code)]

/// Environment variable that explicitly opts missing tools (or `all`) out of the fail-closed guard.
pub const ALLOW_MISSING_TOOLS_VAR: &str = "SAL_ALLOW_MISSING_TOOLS";

/// Whether the `SAL_ALLOW_MISSING_TOOLS` value `val` lets a test skip when `tool` is missing.
///
/// Pure (reads no environment), so the policy is unit-testable without mutating global state.
pub fn parse_allow_missing_tools(val: Option<&str>, tool: &str) -> bool {
    val.is_some_and(|v| {
        v.split(',')
            .map(str::trim)
            .filter(|entry| !entry.is_empty())
            .any(|entry| ["1", "true", "all", tool].iter().any(|w| entry.eq_ignore_ascii_case(w)))
    })
}

/// Whether the process environment (`SAL_ALLOW_MISSING_TOOLS`) lets a test skip when `tool` is missing.
pub fn tool_skip_allowed(tool: &str) -> bool {
    parse_allow_missing_tools(std::env::var(ALLOW_MISSING_TOOLS_VAR).ok().as_deref(), tool)
}

/// The fail-closed decision for a missing `tool`: `None` (explicit skip, with a note) when
/// `allowed`, otherwise a panic naming the tool, its override `env_hint` and the opt-out.
pub fn missing_tool_policy<T>(tool: &str, env_hint: &str, allowed: bool) -> Option<T> {
    if allowed {
        eprintln!("SKIPPED (SAL_ALLOW_MISSING_TOOLS): `{tool}` not found");
        return None;
    }
    panic!(
        "required external tool `{tool}` not found: install it on PATH or point {env_hint} at it. \
         This test fails closed instead of silently skipping; to skip it explicitly set \
         SAL_ALLOW_MISSING_TOOLS={tool} (or SAL_ALLOW_MISSING_TOOLS=all)"
    );
}

/// `found` when the tool was discovered, else [`missing_tool_policy`] under the current environment.
pub fn require_found<T>(tool: &str, env_hint: &str, found: Option<T>) -> Option<T> {
    found.or_else(|| missing_tool_policy(tool, env_hint, tool_skip_allowed(tool)))
}

/// `true` when `available`; otherwise `false` (explicit skip) or a panic, as [`require_found`].
pub fn require_available(tool: &str, env_hint: &str, available: bool) -> bool {
    require_found(tool, env_hint, available.then_some(())).is_some()
}

//! Unit tests for the fail-closed missing-tool guard (`tests/common/missing_tools.rs`) that the
//! `sal-prove`, `sal-emit` and `sal-cli` integration tests share. Every check uses the pure
//! policy helpers, so no test mutates the process environment.

mod common;

use common::missing_tools::{
    ALLOW_MISSING_TOOLS_VAR, missing_tool_policy, parse_allow_missing_tools, require_available, require_found,
    tool_skip_allowed,
};

/// A binary that is never installed anywhere.
const SENTINEL: &str = "sal-nonexistent-sentinel-tool";

#[test]
fn unset_or_unrelated_values_never_allow_a_skip() {
    assert!(!parse_allow_missing_tools(None, "z3"));
    for val in ["", " ", ",", "0", "false", "no", "lean", "z3x", "quint,naga", "al", "z"] {
        assert!(!parse_allow_missing_tools(Some(val), "z3"), "{val:?} must not allow skipping z3");
    }
}

#[test]
fn named_tools_and_wildcards_allow_a_skip_case_insensitively() {
    for val in ["z3", "Z3", " z3 ", "lean,z3", "lean, Z3 ,quint", "1", "true", "TRUE", "all", "ALL", "naga,all"] {
        assert!(parse_allow_missing_tools(Some(val), "z3"), "{val:?} must allow skipping z3");
    }
    assert!(parse_allow_missing_tools(Some("sal-wgsl-runner"), "sal-wgsl-runner"));
    assert!(!parse_allow_missing_tools(Some("sal-wgsl"), "sal-wgsl-runner"));
}

#[test]
#[should_panic(expected = "SAL_ALLOW_MISSING_TOOLS=sal-nonexistent-sentinel-tool")]
fn a_missing_tool_fails_closed_by_default() {
    let _: Option<()> = missing_tool_policy(SENTINEL, "SAL_SENTINEL_BIN", false);
}

#[test]
#[should_panic(expected = "point SAL_SENTINEL_BIN at it")]
fn the_failure_names_the_override_variable() {
    let _: Option<()> = missing_tool_policy(SENTINEL, "SAL_SENTINEL_BIN", false);
}

#[test]
fn an_allowed_missing_tool_skips_explicitly() {
    assert_eq!(missing_tool_policy::<u8>(SENTINEL, "SAL_SENTINEL_BIN", true), None);
}

#[test]
fn a_found_tool_passes_through_untouched() {
    assert_eq!(require_found(SENTINEL, "SAL_SENTINEL_BIN", Some(7_u8)), Some(7));
    assert!(require_available(SENTINEL, "SAL_SENTINEL_BIN", true));
}

/// The environment-reading wrapper agrees with the pure policy for whatever this process has set.
#[test]
fn the_sentinel_guard_follows_the_environment() {
    let allowed = parse_allow_missing_tools(std::env::var(ALLOW_MISSING_TOOLS_VAR).ok().as_deref(), SENTINEL);
    assert_eq!(tool_skip_allowed(SENTINEL), allowed);
    let outcome = std::panic::catch_unwind(|| require_found::<()>(SENTINEL, "SAL_SENTINEL_BIN", None));
    assert_eq!(outcome.is_err(), !allowed, "missing sentinel must panic unless explicitly allowed");
    assert!(outcome.is_err() || outcome.is_ok_and(|v| v.is_none()));
}

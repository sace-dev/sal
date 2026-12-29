//! Shared parse, type-check, and target-matrix helpers for `sal-core` integration tests.

#![allow(dead_code)]

pub mod ast;

use sal_core::{Expr, Item, Stmt, TargetId, check_module, parse_module};

pub const CPU_AND_HOSTED: [TargetId; 9] = [
    TargetId::Native, TargetId::Wasm, TargetId::Wasi, TargetId::C11, TargetId::Embedded,
    TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js,
];

pub fn errors(src: &str) -> Vec<String> {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    match check_module(&module) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

pub fn check_ok(src: &str) {
    let errs = errors(src);
    assert!(errs.is_empty(), "check failed: {errs:#?}\n{src}");
}

pub fn check_err(src: &str, needle: &str) {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let Err(err) = check_module(&module) else {
        panic!("expected check error containing `{needle}`\n{src}");
    };
    let hit = |d: &sal_core::Diagnostic| {
        d.message.contains(needle) || d.suggestion.as_deref().is_some_and(|s| s.contains(needle))
    };
    assert!(
        err.diagnostics.iter().any(hit),
        "expected check error containing `{needle}`, got {:#?}\n{src}",
        err.diagnostics
    );
}

pub fn assert_accepts(label: &str, src: &str) {
    let errs = errors(src);
    assert!(errs.is_empty(), "{label}: expected clean check, got {errs:#?}\n{src}");
}

pub fn assert_rejects(label: &str, src: &str, expected_msg: &str) {
    let errs = errors(src);
    assert!(
        errs.iter().any(|m| m.contains(expected_msg)),
        "{label}: expected diagnostic containing `{expected_msg}`, got {errs:#?}\n{src}"
    );
}

pub fn returned_expr(src: &str) -> Expr {
    let module = parse_module(src).expect("parse");
    let Some(Item::Fn(f)) = module.items.into_iter().next() else {
        panic!("expected fn");
    };
    match f.body.into_iter().last() {
        Some(Stmt::Return { value: Some(e), .. }) => e,
        other => panic!("expected return, got {other:?}"),
    }
}

pub fn mentions(msgs: &[String], needle: &str) -> bool {
    msgs.iter().any(|m| m.contains(needle))
}

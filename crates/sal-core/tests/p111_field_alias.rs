//! Disjoint field-path MVS aliasing between call arguments.

mod common;

use sal_core::{Expr, Span};

const BANK: &str = "record Account\n  balance: Int\nend\nrecord Bank\n  low: Account\n  high: Account\nend\n\
function move(edit from: Account, edit to: Account, amount: Int) returns Unit\n  from.balance = from.balance - amount\n  to.balance = to.balance + amount\n  return Unit\nend\n\
function peek(edit a: Account, b: Account) returns Int\n  a.balance = a.balance + 1\n  return b.balance\nend\n\
function peekBank(edit a: Account, b: Bank) returns Int\n  return b.low.balance\nend\n\
function grow(edit b: Bank, edit a: Account) returns Unit\n  return Unit\nend\n\
function close(take b: Bank, a: Account) returns Int\n  return a.balance\nend\n\
function closeAccount(take a: Account, b: Account) returns Int\n  return b.balance\nend\n";

fn with_call(call: &str) -> String {
    format!("{BANK}function f(edit bank: Bank) returns Int\n  {call}\n  return 0\nend\n")
}

#[test]
fn place_path_lists_variable_and_field_segments() {
    let span = Span::default();
    let bank = Expr::Var("bank".to_string(), span);
    let low = Expr::FieldAccess { base: Box::new(bank.clone()), field: "low".to_string(), span };
    let balance = Expr::FieldAccess { base: Box::new(low.clone()), field: "balance".to_string(), span };
    assert_eq!(bank.place_path(), Some(vec!["bank"]));
    assert_eq!(balance.place_path(), Some(vec!["bank", "low", "balance"]));
    assert_eq!(Expr::IntLit(1, span).place_path(), None);
    let call = Expr::Call { callee: "f".to_string(), args: Vec::new(), span, type_args: Vec::new() };
    assert_eq!(Expr::FieldAccess { base: Box::new(call), field: "x".to_string(), span }.place_path(), None);
}

#[test]
fn disjoint_field_paths_may_be_edited_together() {
    common::check_ok(&with_call("move(edit bank.low, edit bank.high, 5)"));
    common::check_ok(&with_call("let n = peek(edit bank.low, bank.high)"));
}

#[test]
fn overlapping_field_paths_are_rejected() {
    common::check_err(&with_call("let n = peekBank(edit bank.low, bank)"), "MVS aliasing violation: `bank` cannot be passed as `read` while exclusively borrowed via `edit`");
    common::check_err(&with_call("grow(edit bank, edit bank.low)"), "MVS aliasing violation: `bank.low` cannot be passed as `edit` while also accessed in the same call to `grow`");
    common::check_err(&with_call("move(edit bank.low, edit bank.low, 5)"), "MVS aliasing violation: `bank.low` cannot be passed as `edit`");
}

#[test]
fn take_moves_whole_variables_only() {
    common::check_err(
        &format!("{BANK}function f(take bank: Bank) returns Int\n  return close(take bank, bank.high)\nend\n"),
        "MVS aliasing violation: `bank.high` cannot be passed as `read` while moved via `take` in the same call",
    );
    common::check_err(
        &format!("{BANK}function f(take bank: Bank) returns Int\n  return closeAccount(take bank.low, bank.high)\nend\n"),
        "cannot `take` field path `bank.low`: `take` moves a whole variable",
    );
    common::check_ok(&format!("{BANK}function f(take bank: Bank, other: Account) returns Int\n  return close(take bank, other)\nend\n"));
}

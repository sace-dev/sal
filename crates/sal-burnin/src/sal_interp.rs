//! Deterministic tree-walking oracle for checked SAL syntax.

#[path = "sal_interp_heap.rs"]
mod heap;

#[path = "sal_interp_ops.rs"]
mod ops;

#[path = "sal_interp_value.rs"]
mod value;

#[path = "sal_interp_eval.rs"]
mod eval;

use eval::Interpreter;
use sal_core::checker::resolve_module;
use sal_core::{Item, Module, check_module, parse_module};
use std::collections::BTreeMap;
use value::Value;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SalFault {
    Overflow,
    DivByZero,
    CastOverflow,
    Bounds,
    StaleHandle,
    Contract,
    FuelExhausted,
    Runtime(String),
}

#[derive(Debug, Clone, PartialEq)]
pub enum EvalValue {
    Unit,
    Bool(bool),
    Int(i64),
    Int8(i8),
    Int16(i16),
    Int32(i32),
    UInt8(u8),
    UInt16(u16),
    UInt32(u32),
    UInt64(u64),
    Int128(i128),
    UInt128(u128),
    Float32(f32),
    Float64(f64),
    Decimal(i128, u8),
    String(String),
    Bytes(Vec<u8>),
    List(Vec<Self>),
    Map(BTreeMap<String, Self>),
    Record(String, BTreeMap<String, Self>),
    /// Named choice, variant, and payload. Built-in choices use `Option` /
    /// `Result` and their corresponding `Some`, `None`, `Ok`, `Err` variants.
    Choice(String, String, Vec<Self>),
    PoolHandle {
        pool_id: u64,
        slot: usize,
        r#gen: u64,
    },
}

#[derive(Debug, Clone, PartialEq)]
pub enum EvalOutcome {
    Value(EvalValue),
    Fault(SalFault),
}

type Eval<T = Value> = Result<T, SalFault>;

/// Parse and check source, then run the named zero-argument entry.
///
/// # Errors
/// Returns parse, checker, or entry signature errors.
pub fn eval_sal_source(src: &str, entry_fn: &str, fuel: u64) -> Result<EvalOutcome, String> {
    let module = parse_module(src).map_err(|e| e.to_string())?;
    check_module(&module).map_err(|e| format!("{:?}", e.diagnostics))?;
    eval_checked_module(&module, entry_fn, fuel)
}

/// Evaluate the conventional zero-argument `entry` function.
///
/// # Errors
/// Returns parse, checker, or entry signature errors.
pub fn eval_sal_int_entry(src: &str) -> Result<EvalOutcome, String> {
    eval_sal_source(src, "entry", 100_000)
}

/// Run an entry of a previously checked SAL module.
///
/// Invalid or stale pool IDs fault when read, written, or freed.
/// `poolIsLive` remains a non-faulting liveness check. Secret parameters and
/// results use their erased payload representation at the host boundary.
///
/// # Errors
/// Returns an error if the entry is missing or its arity differs from the supplied arguments.
pub fn eval_checked_module_with_args(
    module: &Module,
    entry_fn: &str,
    args: &[EvalValue],
    fuel: u64,
) -> Result<EvalOutcome, String> {
    // @sace-calls runtime
    // @sace-calls run
    // @sace-calls resolve_module
    // Namespaced entries are named by their qualified `a::b::name`.
    Interpreter::run(&resolve_module(module), entry_fn, args, fuel)
}

/// Run a zero-argument entry of a previously checked SAL module.
///
/// # Errors
/// Returns an error if the entry is missing or takes arguments.
pub fn eval_checked_module(
    module: &Module,
    entry_fn: &str,
    fuel: u64,
) -> Result<EvalOutcome, String> {
    eval_checked_module_with_args(module, entry_fn, &[], fuel)
}

/// Parse and check source, then run every `test` item in declaration order.
///
/// # Errors
/// Returns parse or checker errors.
pub fn eval_sal_tests(src: &str, fuel: u64) -> Result<Vec<(String, EvalOutcome)>, String> {
    let module = parse_module(src).map_err(|e| e.to_string())?;
    check_module(&module).map_err(|e| format!("{:?}", e.diagnostics))?;
    Ok(run_checked_tests(&module, fuel))
}

/// Run each `test` of a checked module with its own fuel budget; a failed
/// `assert`/`assertEq` (or any trap) yields `EvalOutcome::Fault`.
#[must_use]
// @sace-calls as_fn
pub fn run_checked_tests(module: &Module, fuel: u64) -> Vec<(String, EvalOutcome)> {
    let resolved = resolve_module(module);
    resolved
        .items
        .iter()
        .filter_map(|item| match item {
            Item::Test(test) => Some(test),
            _ => None,
        })
        .map(|test| {
            // Tests are not callable, so the entry name cannot clash with a function.
            let entry = format!("<test {}>", test.name);
            let mut function = test.as_fn();
            function.sig.name.clone_from(&entry);
            let mut harness = resolved.clone();
            harness.items.push(Item::Fn(function));
            let outcome = Interpreter::run(&harness, &entry, &[], fuel)
                .unwrap_or_else(|message| EvalOutcome::Fault(runtime(message)));
            (test.name.clone(), outcome)
        })
        .collect()
}

fn runtime(message: impl Into<String>) -> SalFault {
    SalFault::Runtime(message.into())
}

//! V2 App 1 (P1): `sal prove` overflowed the Rust stack (SIGABRT) on a body of >= 3,000
//! sequential `if` statements. Each statement is one `let` / `check` link of a straight-line
//! `FIR` chain; Tier 0, the replay interpreter and the SMT encoder now follow such chains in a
//! loop. The chain is built on a large stack, then walked on a 1 MiB thread (recursion of one
//! frame per statement needs several MiB there).

use sal_core::IntWidth;
use sal_mir::fir::{FirModule, lower_module_to_fir};
use sal_prove::interp::{FirVal, Interp};
use sal_prove::smt::EncoderBugs;
use sal_prove::smt::encode_bv::BvDialect;
use sal_prove::smt::vc::encode_owner;
use sal_prove::tier0_module;

const STATEMENTS: usize = 4000;

/// `chain(x)` counts `a` down by one per statement (`a - 1` is a checked subtraction), and
/// `flip(x)` toggles bit 0 once per statement (no checks: a linear-size SMT encoding).
fn deep_chain_source(n: usize) -> String {
    let mut src = String::from("function chain(x: Int) returns Int\n  requires x >= 0 and x <= 100\n  var a = x\n");
    src.push_str(&"  if a > 0\n    a = a - 1\n  end\n".repeat(n));
    src.push_str("  return a\nend\n\nfunction flip(x: Int) returns Int\n  var a = x\n");
    src.push_str(&"  if a >= 0\n    a = a ^ 1\n  end\n".repeat(n));
    src.push_str("  return a + 1\nend\n");
    src
}

/// Parses, checks and lowers [`deep_chain_source`] on a 256 MiB stack.
// @sace-calls deep_chain_source
fn deep_chain_fir() -> FirModule {
    let build = std::thread::Builder::new().stack_size(256 << 20).spawn(|| {
        let module = sal_core::parse_module(&deep_chain_source(STATEMENTS)).unwrap_or_else(|e| panic!("parse: {e}"));
        if let Err(e) = sal_core::check_module(&module) {
            panic!("check: {:?}", e.diagnostics);
        }
        lower_module_to_fir(&module, None).expect("fir")
    });
    build.expect("spawn").join().expect("lowering thread")
}

/// Runs `f` on a 1 MiB thread.
fn on_small_stack<T: Send>(f: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|s| std::thread::Builder::new().stack_size(1 << 20).spawn_scoped(s, f).expect("spawn").join().expect("small-stack thread"))
}

#[test]
// @sace-calls deep_chain_fir
// @sace-calls on_small_stack
fn thousands_of_sequential_ifs_never_overflow_the_prover() {
    let fir = deep_chain_fir();
    let proved = on_small_stack(|| tier0_module(&fir));
    assert!(proved.contains_key("chain") && proved.contains_key("flip"), "{:?}", proved.keys());
    let ran = on_small_stack(|| Interp::new(&fir).call("chain", vec![FirVal::Int(100, IntWidth::Int64)]));
    assert_eq!(ran, Ok(FirVal::Int(0, IntWidth::Int64)));
    let flipped = on_small_stack(|| Interp::new(&fir).call("flip", vec![FirVal::Int(6, IntWidth::Int64)]));
    assert_eq!(flipped, Ok(FirVal::Int(7, IntWidth::Int64)), "an even count of flips is the identity");
    let queries = on_small_stack(|| encode_owner(&fir, "flip", &BvDialect, EncoderBugs::default()).map(|q| q.len()));
    assert!(matches!(queries, Ok(n) if n >= 1), "{queries:?}");
    // Dropping the nested `FIR` recurses per statement too: do it on the large stack.
    std::thread::Builder::new().stack_size(256 << 20).spawn(move || drop(fir)).expect("spawn").join().expect("drop thread");
}

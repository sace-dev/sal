//! End-to-end runtime enforcement tests for `requires`, `ensures`, and `old(...)`
//! across Cranelift JIT, Cranelift AOT, and WebAssembly 1.0.

mod common;

use common::{
    check_sal, compile_and_link_aot, lock_and_reset, node_available, run_aot_case, run_node_wasm,
    run_node_wasm_with_loader,
};
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::wasm::{WasmError, run_wasm_with_runtime};
use sal_native::{JitError, compile_module_native, compile_module_wasm};

const SCALAR_CONTRACTS_SAL: &str = r#"
function requirePos(v: Int) returns Int
  effects none
  requires v > 0
do
  return v * 2
end

function ensureNonNeg(v: Int) returns Int
  effects none
  ensures result >= 0
do
  return v - 10
end

record Status
  code: Int
  ok: Bool
end

function makeStatus(v: Int) returns Status
  effects none
  ensures result.ok == true
do
  return Status(code: v, ok: v >= 0)
end

function callMakeStatus(v: Int) returns Int
  effects none
do
  let s = makeStatus(v)
  return s.code
end
"#;

const EDIT_AND_OLD_SAL: &str = r#"
unit Cents: Int

record Account
  id: Int
  balance: Cents
end

function bumpScalar(edit x: Int, delta: Int, buggy: Int) returns Int
  effects none
  requires delta >= 0
  ensures x == old(x) + delta
do
  if buggy != 0
    x = x + delta + 1
  else
    x = x + delta
  end
  return x
end

function callBumpScalar(init: Int, delta: Int, buggy: Int) returns Int
  effects none
do
  var x = init
  return bumpScalar(edit x, delta, buggy)
end

function transfer(edit from: Account, edit to: Account, amt: Cents, corrupt: Int) returns Int
  effects none
  requires from.id != to.id
  requires amt > 0 Cents
  ensures from.balance + to.balance == old(from.balance) + old(to.balance)
  ensures old(from).id == from.id
do
  from.balance = from.balance - amt
  if corrupt != 0
    to.balance = to.balance + amt + 1 Cents
  else
    to.balance = to.balance + amt
  end
  return to.balance as Int
end

function runTransfer(fromId: Int, toId: Int, initFrom: Int, initTo: Int, amt: Int, corrupt: Int) returns Int
  effects none
do
  var a = Account(id: fromId, balance: initFrom Cents)
  var b = Account(id: toId, balance: initTo Cents)
  return transfer(edit a, edit b, amt Cents, corrupt)
end
"#;

const MULTI_RETURN_SAL: &str = r#"
choice Branch
  Fast(v: Int)
  Slow(v: Int)
end

function multiReturn(tag: Int, v: Int) returns Int
  effects none
  ensures result > 0
do
  if tag == 0
    return v
  end
  var b = Slow(v)
  if tag == 1
    b = Fast(v)
  end
  match b
    case Fast(x)
      return x + 1
    case Slow(x)
      return x - 1
  end
  return 1
end

function voidFallthrough(edit x: Int, delta: Int) returns Unit
  effects none
  ensures x > old(x)
do
  x = x + delta
end

function callVoidFallthrough(init: Int, delta: Int) returns Int
  effects none
do
  var x = init
  voidFallthrough(edit x, delta)
  return x
end
"#;

const DECIMAL_CONTRACTS_SAL: &str = r#"
record DecAccount
  id: Int
  balance: Decimal
end

function decTransfer(edit from: DecAccount, edit to: DecAccount, amt: Decimal, corrupt: Int) returns Decimal
  effects none
  requires amt > 0.0
  ensures from.balance + to.balance == old(from.balance) + old(to.balance)
  ensures from.balance + to.balance == old(from.balance + to.balance)
  ensures result == to.balance
do
  from.balance = from.balance - amt
  if corrupt != 0
    to.balance = to.balance + amt + 0.01
  else
    to.balance = to.balance + amt
  end
  return to.balance
end

function runDecTransfer(corrupt: Int, validAmt: Int) returns Int
  effects none
do
  var a = DecAccount(id: 1, balance: 100.25)
  var b = DecAccount(id: 2, balance: 50.75)
  var amt: Decimal = 0.0
  if validAmt != 0
    amt = 10.50
  end
  let after = decTransfer(edit a, edit b, amt, corrupt)
  let expected: Decimal = 61.25
  if after == expected
    return 1
  end
  return 0
end
"#;

fn assert_jit_trap(res: Result<i64, JitError>, label: &str) {
    assert!(
        matches!(res, Err(JitError::RuntimeTrap { .. })),
        "expected JIT RuntimeTrap for {label}, got {res:?}"
    );
}

#[test]
fn requires_and_ensures_result_enforced_in_jit_aot_and_wasm() {
    let _guard = lock_and_reset();
    let module = check_sal(SCALAR_CONTRACTS_SAL);

    let jit = compile_module_native(&module).expect("JIT compile scalar contracts");
    assert_eq!(jit.call_i64("requirePos", &[5]).expect("v=5"), 10);
    assert_jit_trap(jit.call_i64("requirePos", &[0]), "requires v=0");
    assert_jit_trap(jit.call_i64("requirePos", &[-1]), "requires v=-1");

    assert_eq!(jit.call_i64("ensureNonNeg", &[15]).expect("v=15"), 5);
    assert_eq!(jit.call_i64("ensureNonNeg", &[10]).expect("v=10"), 0);
    assert_jit_trap(jit.call_i64("ensureNonNeg", &[9]), "ensures result=-1");

    assert_eq!(jit.call_i64("callMakeStatus", &[7]).expect("sret ok"), 7);
    assert_jit_trap(jit.call_i64("callMakeStatus", &[-2]), "sret ensures fail");

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
extern int64_t requirePos(int64_t);
extern int64_t ensureNonNeg(int64_t);
extern int64_t callMakeStatus(int64_t);
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "req_ok") == 0) { printf("%lld", (long long)requirePos(5)); return 0; }
    if (strcmp(argv[1], "req_0") == 0) { printf("%lld", (long long)requirePos(0)); return 0; }
    if (strcmp(argv[1], "req_neg") == 0) { printf("%lld", (long long)requirePos(-1)); return 0; }
    if (strcmp(argv[1], "ens_ok") == 0) { printf("%lld", (long long)ensureNonNeg(15)); return 0; }
    if (strcmp(argv[1], "ens_fail") == 0) { printf("%lld", (long long)ensureNonNeg(9)); return 0; }
    if (strcmp(argv[1], "sret_ok") == 0) { printf("%lld", (long long)callMakeStatus(7)); return 0; }
    if (strcmp(argv[1], "sret_fail") == 0) { printf("%lld", (long long)callMakeStatus(-2)); return 0; }
    return 3;
}
"#;
    let (_tmp, exe) = compile_and_link_aot(&module, c_main, "aot_scalar_contracts", None);
    for (arg, expected) in [("req_ok", "10"), ("ens_ok", "5"), ("sret_ok", "7")] {
        let out = run_aot_case(&exe, arg);
        assert!(out.status.success(), "AOT {arg} should pass");
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
    }
    for trap_arg in ["req_0", "req_neg", "ens_fail", "sret_fail"] {
        let out = run_aot_case(&exe, trap_arg);
        assert!(!out.status.success(), "AOT {trap_arg} must trap");
    }

    let wasm = compile_module_wasm(&module).expect("WASM compile scalar contracts");
    if node_available() {
        run_node_wasm(
            &wasm.bytes,
            "if (e.requirePos(5n) !== 10n) throw new Error('req_ok');\n\
             mustTrap('req_0', () => e.requirePos(0n));\n\
             mustTrap('req_neg', () => e.requirePos(-1n));\n\
             if (e.ensureNonNeg(15n) !== 5n) throw new Error('ens_ok');\n\
             if (e.ensureNonNeg(10n) !== 0n) throw new Error('ens_zero');\n\
             mustTrap('ens_fail', () => e.ensureNonNeg(9n));\n\
             if (e.callMakeStatus(7n) !== 7n) throw new Error('sret_ok');\n\
             mustTrap('sret_fail', () => e.callMakeStatus(-2n));",
        );
    }
}

#[test]
fn ensures_old_edit_scalar_and_record_conservation_in_jit_aot_and_wasm() {
    let _guard = lock_and_reset();
    let module = check_sal(EDIT_AND_OLD_SAL);

    let jit = compile_module_native(&module).expect("JIT compile old contracts");
    assert_eq!(jit.call_i64("callBumpScalar", &[10, 5, 0]).expect("bump ok"), 15);
    assert_jit_trap(jit.call_i64("callBumpScalar", &[10, 5, 1]), "bump ensures fail");
    assert_jit_trap(jit.call_i64("callBumpScalar", &[10, -1, 0]), "bump requires fail");

    assert_eq!(jit.call_i64("runTransfer", &[1, 2, 100, 50, 25, 0]).expect("transfer ok"), 75);
    assert_jit_trap(jit.call_i64("runTransfer", &[1, 2, 100, 50, 25, 1]), "conservation fail");
    assert_jit_trap(jit.call_i64("runTransfer", &[1, 1, 100, 50, 25, 0]), "same account req");
    assert_jit_trap(jit.call_i64("runTransfer", &[1, 2, 100, 50, 0, 0]), "zero amt req");

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern int64_t callBumpScalar(int64_t, int64_t, int64_t);
extern int64_t runTransfer(int64_t, int64_t, int64_t, int64_t, int64_t, int64_t);
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "bump_ok") == 0) { printf("%lld", (long long)callBumpScalar(10, 5, 0)); return 0; }
    if (strcmp(argv[1], "bump_fail") == 0) { printf("%lld", (long long)callBumpScalar(10, 5, 1)); return 0; }
    if (strcmp(argv[1], "tx_ok") == 0) { printf("%lld", (long long)runTransfer(1, 2, 100, 50, 25, 0)); return 0; }
    if (strcmp(argv[1], "tx_corrupt") == 0) { printf("%lld", (long long)runTransfer(1, 2, 100, 50, 25, 1)); return 0; }
    if (strcmp(argv[1], "tx_same") == 0) { printf("%lld", (long long)runTransfer(1, 1, 100, 50, 25, 0)); return 0; }
    return 3;
}
"#;
    let (_tmp, exe) = compile_and_link_aot(&module, c_main, "aot_old_contracts", None);
    for (arg, expected) in [("bump_ok", "15"), ("tx_ok", "75")] {
        let out = run_aot_case(&exe, arg);
        assert!(out.status.success(), "AOT {arg} should pass");
        assert_eq!(String::from_utf8_lossy(&out.stdout), expected);
    }
    for trap_arg in ["bump_fail", "tx_corrupt", "tx_same"] {
        let out = run_aot_case(&exe, trap_arg);
        assert!(!out.status.success(), "AOT {trap_arg} must trap");
    }

    let wasm = compile_module_wasm(&module).expect("WASM compile old contracts");
    if node_available() {
        run_node_wasm(
            &wasm.bytes,
            "if (e.callBumpScalar(10n, 5n, 0n) !== 15n) throw new Error('bump_ok');\n\
             mustTrap('bump_fail', () => e.callBumpScalar(10n, 5n, 1n));\n\
             mustTrap('bump_req', () => e.callBumpScalar(10n, -1n, 0n));\n\
             if (e.runTransfer(1n, 2n, 100n, 50n, 25n, 0n) !== 75n) throw new Error('tx_ok');\n\
             mustTrap('tx_corrupt', () => e.runTransfer(1n, 2n, 100n, 50n, 25n, 1n));\n\
             mustTrap('tx_same', () => e.runTransfer(1n, 1n, 100n, 50n, 25n, 0n));\n\
             mustTrap('tx_zero', () => e.runTransfer(1n, 2n, 100n, 50n, 0n, 0n));",
        );
    }
}

#[test]
fn ensures_runs_on_every_return_path_and_void_fallthrough() {
    let _guard = lock_and_reset();
    let module = check_sal(MULTI_RETURN_SAL);

    let jit = compile_module_native(&module).expect("JIT compile multi-return");
    assert_eq!(jit.call_i64("multiReturn", &[0, 5]).expect("if ok"), 5);
    assert_jit_trap(jit.call_i64("multiReturn", &[0, 0]), "if early return fail");
    assert_eq!(jit.call_i64("multiReturn", &[1, 0]).expect("match Fast ok"), 1);
    assert_jit_trap(jit.call_i64("multiReturn", &[1, -1]), "match Fast fail");
    assert_eq!(jit.call_i64("multiReturn", &[2, 2]).expect("match Slow ok"), 1);
    assert_jit_trap(jit.call_i64("multiReturn", &[2, 1]), "match Slow fail");
    assert_eq!(jit.call_i64("callVoidFallthrough", &[10, 1]).expect("void ok"), 11);
    assert_jit_trap(jit.call_i64("callVoidFallthrough", &[10, 0]), "void fallthrough fail");

    let c_main = r#"
#include <stdint.h>
#include <stdio.h>
#include <string.h>
extern int64_t multiReturn(int64_t, int64_t);
extern int64_t callVoidFallthrough(int64_t, int64_t);
int main(int argc, char **argv) {
    if (argc < 2) return 2;
    if (strcmp(argv[1], "if_fail") == 0) { printf("%lld", (long long)multiReturn(0, 0)); return 0; }
    if (strcmp(argv[1], "fast_fail") == 0) { printf("%lld", (long long)multiReturn(1, -1)); return 0; }
    if (strcmp(argv[1], "slow_fail") == 0) { printf("%lld", (long long)multiReturn(2, 1)); return 0; }
    if (strcmp(argv[1], "void_fail") == 0) { printf("%lld", (long long)callVoidFallthrough(10, 0)); return 0; }
    if (strcmp(argv[1], "void_ok") == 0) { printf("%lld", (long long)callVoidFallthrough(10, 3)); return 0; }
    return 3;
}
"#;
    let (_tmp, exe) = compile_and_link_aot(&module, c_main, "aot_multi_return", None);
    let ok_out = run_aot_case(&exe, "void_ok");
    assert!(ok_out.status.success());
    assert_eq!(String::from_utf8_lossy(&ok_out.stdout), "13");
    for trap_arg in ["if_fail", "fast_fail", "slow_fail", "void_fail"] {
        let out = run_aot_case(&exe, trap_arg);
        assert!(!out.status.success(), "AOT {trap_arg} must trap");
    }

    let wasm = compile_module_wasm(&module).expect("WASM compile multi-return");
    if node_available() {
        run_node_wasm(
            &wasm.bytes,
            "if (e.multiReturn(0n, 5n) !== 5n) throw new Error('if_ok');\n\
             mustTrap('if_fail', () => e.multiReturn(0n, 0n));\n\
             if (e.multiReturn(1n, 0n) !== 1n) throw new Error('fast_ok');\n\
             mustTrap('fast_fail', () => e.multiReturn(1n, -1n));\n\
             if (e.multiReturn(2n, 2n) !== 1n) throw new Error('slow_ok');\n\
             mustTrap('slow_fail', () => e.multiReturn(2n, 1n));\n\
             if (e.callVoidFallthrough(10n, 1n) !== 11n) throw new Error('void_ok');\n\
             mustTrap('void_fail', () => e.callVoidFallthrough(10n, 0n));",
        );
    }
}

#[test]
fn decimal128_old_conservation_invariant_in_jit_and_wasm() {
    let _guard = lock_and_reset();
    let module = check_sal(DECIMAL_CONTRACTS_SAL);

    let jit = compile_module_native(&module).expect("JIT compile decimal contracts");
    assert_eq!(jit.call_i64("runDecTransfer", &[0, 1]).expect("dec ok"), 1);
    assert_eq!(sal_rt_live_allocations(), 0, "JIT dec pass leaked handles");
    assert_jit_trap(jit.call_i64("runDecTransfer", &[1, 1]), "JIT dec ensures fail");
    assert_eq!(sal_rt_live_allocations(), 0, "JIT dec ensures trap leaked handles");
    assert_jit_trap(jit.call_i64("runDecTransfer", &[0, 0]), "JIT dec requires fail");
    assert_eq!(sal_rt_live_allocations(), 0, "JIT dec requires trap leaked handles");

    let wasm = compile_module_wasm(&module).expect("WASM compile decimal contracts");
    assert_eq!(
        run_wasm_with_runtime(&wasm.bytes, "runDecTransfer", &[0, 1]).expect("wasm dec ok"),
        1
    );
    assert_eq!(sal_rt_live_allocations(), 0, "WASM dec pass leaked handles");
    assert!(matches!(
        run_wasm_with_runtime(&wasm.bytes, "runDecTransfer", &[1, 1]),
        Err(WasmError::Trap { .. })
    ));
    assert_eq!(sal_rt_live_allocations(), 0, "WASM dec ensures trap leaked handles");
    assert!(matches!(
        run_wasm_with_runtime(&wasm.bytes, "runDecTransfer", &[0, 0]),
        Err(WasmError::Trap { .. })
    ));
    assert_eq!(sal_rt_live_allocations(), 0, "WASM dec requires trap leaked handles");

    if node_available() {
        run_node_wasm_with_loader(
            &wasm.bytes,
            &wasm.js_loader,
            false,
            "if (loaded.runDecTransfer(0n, 1n) !== 1n) throw new Error('es dec ok');\n\
             mustTrap('es dec ensures', () => loaded.runDecTransfer(1n, 1n));\n\
             mustTrap('es dec requires', () => loaded.runDecTransfer(0n, 0n));",
        );
    }
}

#[test]
fn wasm_contract_trap_releases_decimal128_handles() {
    let _guard = lock_and_reset();
    let sal = "\
function leakDecOnWasmContractTrap(bad: Int) returns Int\n  effects none\n  requires (bad != 2) or ((1.5 + 2.5) < 0.0)\n  ensures result > 0\ndo\n  let a: Decimal = 12.34\n  let b: Decimal = a + 56.78\n  if bad != 0\n    return 0\n  end\n  return b as Int\nend\n";
    let module = check_sal(sal);
    let wasm = compile_module_wasm(&module).expect("WASM compile leakDecOnWasmContractTrap");
    assert_eq!(run_wasm_with_runtime(&wasm.bytes, "leakDecOnWasmContractTrap", &[0]).expect("ok"), 69);
    assert_eq!(sal_rt_live_allocations(), 0);
    assert!(matches!(run_wasm_with_runtime(&wasm.bytes, "leakDecOnWasmContractTrap", &[1]), Err(WasmError::Trap { .. })));
    assert_eq!(sal_rt_live_allocations(), 0);
    if node_available() {
        run_node_wasm_with_loader(
            &wasm.bytes,
            &wasm.js_loader,
            false,
            "const h = mod.createDecimalHost();\n\
             const { instance } = await WebAssembly.instantiate(bytes, { env: h.env });\n\
             if (instance.exports.leakDecOnWasmContractTrap(0n) !== 69n) throw new Error('ok');\n\
             if (h.liveAllocations() !== 0) throw new Error('ok leak: ' + h.liveAllocations());\n\
             mustTrap('ensures', () => instance.exports.leakDecOnWasmContractTrap(1n));\n\
             if (h.liveAllocations() !== 0) throw new Error('ensures leak: ' + h.liveAllocations());\n\
             mustTrap('requires', () => instance.exports.leakDecOnWasmContractTrap(2n));\n\
             if (h.liveAllocations() !== 0) throw new Error('requires leak: ' + h.liveAllocations());",
        );
    }
}

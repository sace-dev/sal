use super::common::check_sal;
use super::{RUNTIME, int};
use sal_burnin::rng::Rng;
use sal_burnin::sal_interp::{
    EvalOutcome, EvalValue, SalFault, eval_checked_module_with_args, eval_sal_int_entry,
};
use sal_codegen::compile_module_native;
use sal_codegen::jit::JitError;

fn jit_parity(source: &str, args: &[EvalValue], abi_args: &[i64], expected: i64) {
    let module = check_sal(source);
    let native = compile_module_native(&module).unwrap_or_else(|error| panic!("{error}\n{source}"));
    assert_eq!(
        native.call_i64("entry", abi_args).expect("JIT entry"),
        expected,
        "{source}"
    );
    assert_eq!(
        eval_checked_module_with_args(&module, "entry", args, 100_000).expect("interpreter entry"),
        int(expected),
        "{source}"
    );
}

#[test]
fn generated_heap_ast_agrees_with_reference_and_jit() {
    use sal_burnin::gen_heap_ast::{HeapAstFamily, generate_heap_ast_case};

    let _guard = RUNTIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    for family in [
        HeapAstFamily::StringBytes,
        HeapAstFamily::CowListMap,
        HeapAstFamily::GenPool,
        HeapAstFamily::ValidSecretMust,
    ] {
        for seed in 0x5a1_b000..0x5a1_b010 {
            let case = generate_heap_ast_case(&mut Rng::new(seed), seed, family);
            let args: Vec<_> = case
                .entry_args
                .iter()
                .copied()
                .map(EvalValue::Int)
                .collect();
            let module = check_sal(&case.source);
            let native = compile_module_native(&module).expect("compile generated heap case");
            assert_eq!(
                native
                    .call_i64("entry", &case.entry_args)
                    .expect("generated JIT entry"),
                case.expected,
                "{seed:#x}\n{}",
                case.source
            );
            let outcome = eval_checked_module_with_args(&module, "entry", &args, 100_000)
                .expect("generated interpreter entry");
            let expected = if case.expected_stale {
                EvalOutcome::Fault(SalFault::StaleHandle)
            } else {
                int(case.expected)
            };
            assert_eq!(outcome, expected, "{seed:#x}\n{}", case.source);
        }
    }
}

#[test]
fn pool_reuses_slots_without_reviving_stale_ids() {
    let _guard = RUNTIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    let setup = "function entry() returns Int effects [alloc] do
      let pool = poolNewBounded(1)
      let previous = poolAlloc(pool, 1)
      if not poolFree(pool, previous)
        return -1
      end
      let current = poolAlloc(pool, 2)
      if poolIsLive(pool, previous) or not poolSet(pool, current, 42)
        return -2
      end";
    jit_parity(
        &format!("{setup}\n return poolGet(pool, current)\nend"),
        &[],
        &[],
        42,
    );
    // A stale `poolSet` / `poolFree` is `false` in both (the runtime's contract); a stale read
    // still faults.
    for (operation, jit_traps, interp) in [
        ("return poolGet(pool, previous)", true, EvalOutcome::Fault(SalFault::StaleHandle)),
        ("if poolSet(pool, previous, 9)\n return 1\n end\n return 0", false, EvalOutcome::Value(EvalValue::Int(0))),
        ("if poolFree(pool, previous)\n return 1\n end\n return 0", false, EvalOutcome::Value(EvalValue::Int(0))),
    ] {
        let source = format!("{setup}\n {operation}\nend");
        let module = check_sal(&source);
        let native = compile_module_native(&module).expect("compile stale pool case");
        if jit_traps {
            assert!(
                matches!(
                    native.call_i64("entry", &[]),
                    Err(sal_codegen::JitError::RuntimeTrap { .. })
                ),
                "stale poolGet must trap in JIT"
            );
        } else {
            assert_eq!(
                native.call_i64("entry", &[]).expect("JIT bool setter result"),
                0
            );
        }
        assert_eq!(eval_sal_int_entry(&source).expect("stale pool case"), interp);
    }
}

#[test]
fn float_widths_and_casts_match_jit() {
    let _guard = RUNTIME
        .lock()
        .unwrap_or_else(std::sync::PoisonError::into_inner);
    for (body, expected) in [
        (
            "let x: Float32 = 16777216.0\n let y = x + 1.0\n return y as Int",
            16_777_216,
        ),
        (
            "let x: Float64 = 16777216.0\n let y = x + 1.0\n return y as Int",
            16_777_217,
        ),
        ("let x: Float32 = -128.75\n return (x as Int8) as Int", -128),
        ("let x: Float64 = -0.75\n return (x as UInt64) as Int", 0),
        (
            "let x: UInt64 = 18446744073709549568\n let y = x as Float64\n if (y as UInt64) == x\n return 1\n end\n return 0",
            1,
        ),
        (
            "let x: Float64 = 1.0\n let z = x - x\n let nan = z / z\n if nan != nan and not (nan >= x)\n return 1\n end\n return 0",
            1,
        ),
        (
            "let x: Float64 = 1.0\n let z = x - x\n let inf = (x / z) as Float32\n if inf > 3.0\n return 1\n end\n return 0",
            1,
        ),
    ] {
        jit_parity(
            &format!("function entry() returns Int do\n {body}\nend"),
            &[],
            &[],
            expected,
        );
    }
    for body in [
        "let x: Float32 = 128.0\n return (x as Int8) as Int",
        "let x: Float64 = 9223372036854775808.0\n return x as Int",
        "let z: Float64 = 0.0\n return (z / z) as Int",
        "let z: Float32 = 0.0\n return (1.0 / z) as Int",
    ] {
        let source = format!("function entry() returns Int do\n {body}\nend");
        let module = check_sal(&source);
        let native = compile_module_native(&module).expect("compile float cast");
        assert!(
            matches!(
                native.call_i64("entry", &[]),
                Err(JitError::RuntimeTrap { .. })
            ),
            "{source}"
        );
        assert_eq!(
            eval_sal_int_entry(&source).expect("float cast"),
            EvalOutcome::Fault(SalFault::CastOverflow)
        );
    }
}

#[test]
fn try_unwraps_and_propagates_to_the_current_function() {
    let ok = EvalValue::Choice("Result".into(), "Ok".into(), vec![EvalValue::Int(41)]);
    let err = EvalValue::Choice(
        "Result".into(),
        "Err".into(),
        vec![EvalValue::String("bad".into())],
    );
    let module = check_sal(
        "function probe(input: Result<Int, String>) returns Result<Int, String> do
      let value = try input
      let safe = 1 / (value - 40)
      return input
    end
    function entry(input: Result<Int, String>) returns Int do
      match probe(input)
        case Ok(value)
          return value + 1
        case Err(_)
          return -1
      end
    end",
    );
    for (arg, expected) in [(ok, 42), (err, -1)] {
        assert_eq!(
            eval_checked_module_with_args(&module, "entry", &[arg], 100).expect("Result try"),
            int(expected)
        );
    }

    let none = EvalValue::Choice("Option".into(), "None".into(), Vec::new());
    let some = EvalValue::Choice("Option".into(), "Some".into(), vec![EvalValue::Int(9)]);
    let module = check_sal(
        "function entry(input: Option<Int>, fallback: Option<Int>) returns Option<Int> do
      if (try input) > 0
        return fallback
      end
      return input
    end",
    );
    for (arg, expected) in [(none.clone(), none), (some.clone(), some.clone())] {
        assert_eq!(
            eval_checked_module_with_args(&module, "entry", &[arg, some.clone()], 100)
                .expect("Option try"),
            EvalOutcome::Value(expected),
        );
    }
}

#[test]
fn pop_and_remove_preserve_the_cloned_collections() {
    let source = "extern function listPop(list: Int) returns Int effects [alloc, ffi]
    extern function mapRemove(map: Int, key: Int) returns Bool effects [alloc, ffi]
    function entry() returns Int effects [alloc, ffi] do
      let originalList = listNew()
      let _length = listPush(originalList, 17)
      let copiedList = listClone(originalList)
      let originalMap = mapNew()
      let _inserted = mapSet(originalMap, 1, 23)
      let copiedMap = mapClone(originalMap)
      let popped = listPop(originalList)
      if not mapRemove(originalMap, 1) or mapHas(originalMap, 1)
        return -1
      end
      if listLength(originalList) != 0 or mapLength(originalMap) != 0
        return -2
      end
      return popped + listGet(copiedList, 0) + mapGet(copiedMap, 1)
    end";
    assert_eq!(eval_sal_int_entry(source).expect("pop and remove"), int(57));
}

#[test]
fn secret_payload_round_trips_through_calls_and_aggregates() {
    let source = "record Envelope
      value: Secret<Int>
    end
    function wrap(value: Secret<Int>) returns Envelope do
      return Envelope(value: value)
    end
    function entry(value: Secret<Int>) returns Secret<Int> do
      return wrap(value).value
    end";
    let module = check_sal(source);
    assert_eq!(
        eval_checked_module_with_args(&module, "entry", &[EvalValue::Int(123_456)], 100)
            .expect("secret round trip"),
        int(123_456),
    );
}

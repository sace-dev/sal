use sal_core::{check_module, parse_module, pretty_print_module};

#[test]
fn pure_sal_option_result_pipeline_with_try_checks_cleanly() {
    let src = r#"
must record PipeLease
  leaseId: Int
  quota: Int
end

extern function pipeConsumeLease(take lease: PipeLease) returns Result<Int, Int> effects [io, ffi]

function pipeParsePositive(raw: Int) returns Result<Int, Int>
  effects none
do
  if raw <= 0
    return Err(-1)
  end
  return Ok(raw)
end

function pipeValidateBound(n: Int, limit: Int) returns Result<Int, Int>
  effects none
do
  if n > limit
    return Err(422)
  end
  return Ok(n * 2)
end

function pipeChainResult(rawA: Int, rawB: Int) returns Result<Int, Int>
  effects none
do
  let a: Int = try pipeParsePositive(rawA)
  let b: Int = try pipeParsePositive(rawB)
  let scaledA: Int = try pipeValidateBound(a, 1000)
  let scaledB: Int = try pipeValidateBound(b, 1000)
  return Ok(scaledA + scaledB)
end

function pipeLookupOption(slot: Int) returns Option<Int>
  effects none
do
  if slot == 1
    return Some(100)
  end
  if slot == 2
    return Some(250)
  end
  return None
end

function pipeCombineOptions(s1: Int, s2: Int) returns Option<Int>
  effects none
do
  let v1: Int = try pipeLookupOption(s1)
  let v2: Int = try pipeLookupOption(s2)
  return Some(v1 + v2)
end

function pipeCommitWithLease(take lease: PipeLease, raw: Int) returns Result<Int, Int>
  effects [io, ffi]
do
  let consumed: Int = try pipeConsumeLease(take lease)
  let checked: Int = try pipeParsePositive(raw)
  return Ok(consumed + checked)
end

function pipeUnwrapOptionOr(opt: Option<Int>, fallback: Int) returns Int
  effects none
do
  match opt
    case Some(v)
      return v
    case None
      return fallback
  end
end

function pipeUnwrapResultOr(res: Result<Int, Int>, errScale: Int) returns Int
  effects none
do
  match res
    case Ok(v)
      return v
    case Err(code)
      return 0 - (code * errScale)
  end
end
"#;
    let module = parse_module(src).expect("parse pure-SAL Option/Result pipeline");
    check_module(&module).expect("pure-SAL Option/Result constructors + try + must should check");

    let formatted = pretty_print_module(&module);
    let reparsed = parse_module(&formatted).expect("reparse formatted module");
    check_module(&reparsed).expect("reparsed module must still type-check");
    assert_eq!(pretty_print_module(&reparsed), formatted);
}

#[test]
fn option_result_ctors_handle_inference_comparisons_and_linear_must() {
    let src = r#"
must record PipeLease
  leaseId: Int
  quota: Int
end

extern function pipeConsumeLease(take lease: PipeLease) returns Result<Int, Int> effects [io, ffi]

function wrapLeaseOption(take lease: PipeLease) returns Option<PipeLease>
  effects none
do
  return Some(take lease)
end

function wrapLeaseResult(take lease: PipeLease, ok: Bool) returns Result<PipeLease, Int>
  effects [io, ffi]
do
  if ok
    return Ok(take lease)
  end
  let _ = try pipeConsumeLease(take lease)
  return Err(-2)
end

function compareAndInfer(opt: Option<Int>, res: Result<Int, Int>) returns Result<String, Int>
  effects none
do
  let inferred = Some(7)
  let empty: Option<Int> = None
  let byteOpt: Option<UInt8> = Some(255)
  let nested: Option<Option<Int>> = Some(None)
  let okVal: Int = try Ok(42)
  if opt == None or None == opt or res == Err(-1) or inferred == None
    return Err(-1)
  end
  if empty == None and byteOpt == None and nested == None and okVal > 0
    return Ok("ok")
  end
  return Ok("done")
end
"#;
    let module = parse_module(src).expect("parse Option/Result inference + linear must");
    check_module(&module).expect("inference, comparisons, and linear must wrapping should check");
}

#[test]
fn rejects_wrong_payload_mismatched_err_and_missing_type_context() {
    for (label, src, expected_msg) in [
        (
            "wrong_some_payload",
            "function f() returns Option<Int> do\n  return Some(\"bad\")\nend",
            "expected `Option<Int>`, got `Option<String>`",
        ),
        (
            "wrong_ok_payload",
            "function f() returns Result<Int, Int> do\n  return Ok(\"bad\")\nend",
            "expected `Result<Int, Int>`, got `Result<String, Int>`",
        ),
        (
            "wrong_err_payload",
            "function f() returns Result<Int, Int> do\n  return Err(\"bad\")\nend",
            "expected `Result<Int, Int>`, got `Result<Int, String>`",
        ),
        (
            "mismatched_try_err_type",
            "function inner() returns Result<Int, String> do\n  return Err(\"boom\")\nend\nfunction outer() returns Result<Int, Int> do\n  let v: Int = try inner()\n  return Ok(v)\nend",
            "compatible `Result` type",
        ),
        (
            "none_in_result_context",
            "function f() returns Result<Int, Int> do\n  return None\nend",
            "`None` constructs `Option<T>`, cannot match expected type `Result<Int, Int>`",
        ),
        (
            "ok_in_option_context",
            "function f() returns Option<Int> do\n  return Ok(1)\nend",
            "`Ok` constructs `Result<T, E>`, cannot match expected type `Option<Int>`",
        ),
        (
            "err_in_option_context",
            "function f() returns Option<Int> do\n  return Err(-1)\nend",
            "`Err` constructs `Result<T, E>`, cannot match expected type `Option<Int>`",
        ),
        (
            "unannotated_none",
            "function f() returns Int do\n  let x = None\n  return 0\nend",
            "cannot infer type argument for `None`",
        ),
        (
            "unannotated_ok",
            "function f() returns Int do\n  let x = Ok(1)\n  return 0\nend",
            "cannot infer error type `E` for `Ok(...)`",
        ),
        (
            "unannotated_err",
            "function f() returns Int do\n  let x = Err(-1)\n  return 0\nend",
            "cannot infer ok type `T` for `Err(...)`",
        ),
        (
            "some_u8_out_of_range",
            "function f() returns Option<UInt8> do\n  return Some(256)\nend",
            "out of range",
        ),
        (
            "bare_some_without_parens",
            "function f() returns Option<Int> do\n  return Some\nend",
            "variant `Some` requires 1 argument",
        ),
        (
            "none_with_argument",
            "function f() returns Option<Int> do\n  return None(1)\nend",
            "variant `None` expects 0 argument(s), got 1",
        ),
        (
            "record_named_unit",
            "record Unit\n  x: Int\nend\nfunction f() returns Result<Unit, Int>\n  return Ok()\nend",
            "variant `Ok` expects 1 argument, got 0",
        ),
        (
            "choice_named_unit",
            "choice Unit\n  Single\nend\nfunction f() returns Result<Unit, Int>\n  return Ok()\nend",
            "variant `Ok` expects 1 argument, got 0",
        ),
        (
            "unit_named_unit",
            "unit Unit: Int\nfunction f() returns Result<Unit, Int>\n  return Ok()\nend",
            "variant `Ok` expects 1 argument, got 0",
        ),
        (
            "ok_with_two_args",
            "function f() returns Result<Int, Int> do\n  return Ok(1, 2)\nend",
            "variant `Ok` expects 1 argument, got 2",
        ),
    ] {
        let m = parse_module(src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(expected_msg)),
            "{label}: expected `{expected_msg}`, got {:?}",
            err.diagnostics
        );
    }
}

#[test]
fn rejects_linear_must_leaks_and_copies_with_option_result_and_try() {
    let base = r#"
must record PipeLease
  leaseId: Int
  quota: Int
end

extern function pipeConsumeLease(take lease: PipeLease) returns Result<Int, Int> effects [io, ffi]

function pipeParsePositive(raw: Int) returns Result<Int, Int>
  effects none
do
  if raw <= 0
    return Err(-1)
  end
  return Ok(raw)
end
"#;
    for (label, fn_src, expected_msg) in [
        (
            "leak_must_across_try",
            "function bad(take lease: PipeLease, raw: Int) returns Result<Int, Int> effects [io, ffi] do\n  let checked: Int = try pipeParsePositive(raw)\n  let consumed: Int = try pipeConsumeLease(take lease)\n  return Ok(checked + consumed)\nend",
            "was not consumed before scope exit",
        ),
        (
            "copy_must_into_some",
            "function bad(take lease: PipeLease) returns Option<PipeLease> do\n  return Some(lease)\nend",
            "cannot copy or read linear `must` value",
        ),
        (
            "copy_must_into_ok",
            "function bad(take lease: PipeLease) returns Result<PipeLease, Int> do\n  return Ok(lease)\nend",
            "cannot copy or read linear `must` value",
        ),
        (
            "double_take_after_some",
            "function bad(take lease: PipeLease) returns Result<Int, Int> effects [io, ffi] do\n  let wrapped: Option<PipeLease> = Some(take lease)\n  match wrapped\n    case Some(l)\n      let _ = try pipeConsumeLease(take l)\n    case None\n  end\n  return pipeConsumeLease(take lease)\nend",
            "use of moved value `lease`",
        ),
        (
            "unconsumed_result_of_must",
            "function bad(take lease: PipeLease) returns Int do\n  let r: Result<PipeLease, Int> = Ok(take lease)\n  return 0\nend",
            "was not consumed before scope exit",
        ),
    ] {
        let src = format!("{base}\n{fn_src}\n");
        let m = parse_module(&src).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains(expected_msg)),
            "{label}: expected `{expected_msg}`, got {:?}",
            err.diagnostics
        );
    }
}

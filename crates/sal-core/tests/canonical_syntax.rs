use sal_core::{
    SymbolRefKind, TokenKind, check_module, extract_contract, extract_refs, parse_module,
    pretty_print_module, tokenize,
};

#[test]
fn parses_and_roundtrips_canonical_functions_match_and_else_if() {
    let src = r#"
unit Cents: Int

choice TransferOutcome
  Applied(fee: Cents)
  InsufficientFunds(shortfall: Cents)
end

function classify(value: Int) returns Int
do
  if value < 0
    return -1
  else if value == 0
    return 0
  else if value < 10
    return 1
  else
    return 2
  end
end

function describe(outcome: TransferOutcome) returns String
  effects [io]
do
  match outcome
    case Applied(fee)
      printText("applied")
      let _ = printInt(fee as Int)
      return "applied"
    case InsufficientFunds(shortfall)
      printText("rejected")
      let _ = printInt(shortfall as Int)
      return "insufficientFunds"
  end
end

function matchWithElse(code: Int) returns Int
do
  var total = 0
  match code
    case 0
      total = 10
      return total
    case -1
      total = 20
      return total
    else
      total = 30
      return total
  end
end

function unitDefault()
do
  return
end
"#;
    let module = parse_module(src).expect("parse canonical module");
    check_module(&module).expect("check canonical module");

    let printed = pretty_print_module(&module);
    assert!(!printed.contains("fn "), "pretty output must not emit `fn`: {printed}");
    assert!(!printed.contains("->"), "pretty output must not emit `->`: {printed}");
    assert!(!printed.contains("I64"), "pretty output must not emit `I64`: {printed}");
    assert!(printed.contains("function classify(value: Int) returns Int"));
    assert!(printed.contains("else if value == 0"));
    assert!(printed.contains("case Applied(fee)"));
    assert!(printed.contains("  else\n"));

    let reparsed = parse_module(&printed).expect("reparse pretty output");
    check_module(&reparsed).expect("recheck pretty output");

    let contract = extract_contract(&module.items[2]);
    assert!(contract.surface.starts_with("function classify(value: Int) returns Int"));
    assert!(!contract.surface.contains("->"));
}

#[test]
fn lexes_hex_and_binary_literals_and_rejects_overflow_or_bad_digits() {
    let tokens = tokenize(
        "0xFF 0x1A2B 0X10_00 0b1010 0B1100_0011 0x7FFF_FFFF_FFFF_FFFF 0xFFFF_FFFF_FFFF_FFFF",
    )
    .expect("lex radix literals");
    let ints: Vec<u128> = tokens
        .into_iter()
        .filter_map(|t| match t.kind {
            TokenKind::Int(v) => Some(v),
            _ => None,
        })
        .collect();
    assert_eq!(
        ints,
        vec![
            0xFF,
            0x1A2B,
            0x1000,
            0b1010,
            0b1100_0011,
            u128::try_from(i64::MAX).expect("i64::MAX"),
            u128::from(u64::MAX),
        ]
    );

    let hex_overflow = tokenize("0x1_0000_0000_0000_0000_0000_0000_0000_0000").unwrap_err();
    assert!(hex_overflow.message.contains("overflow"), "got: {}", hex_overflow.message);

    let bin_overflow = tokenize(
        "0b100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    )
    .unwrap_err();
    assert!(bin_overflow.message.contains("overflow"), "got: {}", bin_overflow.message);

    // 2^63 is valid as UInt64 but still rejected for signed 64-bit Int
    let u64_ok = parse_module("function ok() returns UInt64 do\n  return 0x8000_0000_0000_0000\nend")
        .expect("parse u64 hex");
    check_module(&u64_ok).expect("0x8000_0000_0000_0000 fits in UInt64");
    let i64_bad = parse_module("function bad() returns Int do\n  return 0x8000_0000_0000_0000\nend")
        .expect("parse i64 overflow hex");
    assert!(check_module(&i64_bad).is_err(), "0x8000_0000_0000_0000 must fail Int64 range");

    assert!(tokenize("0x").is_err());
    assert!(tokenize("0b").is_err());
    assert!(tokenize("0x1G").is_err());
    assert!(tokenize("0b102").is_err());
}

#[test]
fn habit_aware_errors_reject_fn_arrows_triple_eq_and_legacy_types() {
    let fn_err = parse_module("fn add(a: Int, b: Int) returns Int do\n  return a + b\nend")
        .unwrap_err();
    assert!(fn_err.message.contains("use `function` instead of `fn`"), "got: {}", fn_err.message);

    let extern_fn_err = parse_module("extern fn probe() returns Int").unwrap_err();
    assert!(
        extern_fn_err.message.contains("use `function` instead of `fn`"),
        "got: {}",
        extern_fn_err.message
    );

    let arrow_sig = parse_module("function f() -> Int do\n  return 1\nend").unwrap_err();
    assert!(arrow_sig.message.contains("returns Type"), "got: {}", arrow_sig.message);
    assert!(arrow_sig.message.contains("case Pattern"), "got: {}", arrow_sig.message);

    let arrow_match = parse_module(
        "function f(x: Int) returns Int do\n  match x\n    0 -> return 1\n  end\nend",
    )
    .unwrap_err();
    assert!(arrow_match.message.contains("zero `->` arrows"), "got: {}", arrow_match.message);

    let eq3 = tokenize("a === b").unwrap_err();
    assert!(eq3.message.contains("=="), "got: {}", eq3.message);

    let ne3 = tokenize("a !== b").unwrap_err();
    assert!(ne3.message.contains("!="), "got: {}", ne3.message);

    let legacy_int = parse_module("function f(x: I64) returns Int do\n  return 0\nend")
        .expect("parse legacy I64");
    let err_i64 = check_module(&legacy_int).expect_err("must reject legacy I64");
    assert!(
        err_i64
            .diagnostics
            .iter()
            .any(|d| d.message.contains("use `Int` (or `Int64`) instead of `I64`")),
        "unexpected diags: {:?}",
        err_i64.diagnostics
    );

    let legacy_float = parse_module("function f(x: F64) returns Float do\n  return 0.0\nend")
        .expect("parse legacy F64");
    let err_f64 = check_module(&legacy_float).expect_err("must reject legacy F64");
    assert!(
        err_f64
            .diagnostics
            .iter()
            .any(|d| d.message.contains("use `Float` (or `Float64`) instead of `F64`")),
        "unexpected diags: {:?}",
        err_f64.diagnostics
    );
}

#[test]
fn recognizes_all_portable_builtin_types_and_int64_float64_aliases() {
    let src = r#"
unit Millivolts: Int64

record HardwareFrame
  a: Int8
  b: Int16
  c: Int32
  d: Int64
  e: UInt8
  f: UInt16
  g: UInt32
  h: UInt64
  i: Float32
  j: Float64
  k: Decimal
  raw: Bytes
  buf: Array<Int>
  tags: Set<Int>
  inbox: Queue<String>
end

function aliasRoundtrip(n: Int64, x: Float64) returns Int
do
  let mv: Millivolts = 0xFF Millivolts
  let sum: Int64 = n + (mv as Int) + 0b1010
  let scaled: Float = x * 2.0
  let _ = scaled
  return sum
end
"#;
    let module = parse_module(src).expect("parse portable types");
    check_module(&module).expect("all portable builtin types and aliases check cleanly");
    assert!(
        extract_refs(&module.items[1])
            .iter()
            .all(|r| r.kind != SymbolRefKind::TypeRef),
        "builtin types must not be reported as user TypeRefs: {:?}",
        extract_refs(&module.items[1])
    );
}

#[test]
fn rejects_legacy_snake_case_builtins_and_accepts_camelcase_builtins() {
    let legacy = parse_module("function legacyCall(s: String) returns Int do\n  return str_len(s)\nend")
        .expect("parse");
    let err = check_module(&legacy).expect_err("legacy str_len must be rejected");
    assert!(
        err.diagnostics
            .iter()
            .any(|d| d.message.contains("unknown function or type `str_len`")),
        "unexpected diags: {:?}",
        err.diagnostics
    );

    let canonical = parse_module(
        "function modern(s: String) returns Int do\n  return stringLength(s) + stringByteAt(s, 0)\nend",
    )
    .expect("parse");
    check_module(&canonical).expect("canonical camelCase builtins check cleanly");
}

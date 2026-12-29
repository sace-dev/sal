use sal_core::{
    EffectSet, Expr, FnDecl, FnSig, Item, Module, Span, Stmt, TokenKind, TypeExpr, check_module,
    parse_module, tokenize,
};
use std::collections::BTreeSet;

#[test]
fn non_ascii_input_returns_clean_lex_error_without_panic() {
    for bad in ["x éé", "return 1 €", "é", "€", "a==é", "\"\\é\""] {
        let err = tokenize(bad).expect_err(bad);
        assert!(!err.message.is_empty(), "expected message for `{bad}`");
    }
    let tokens = tokenize("-- café €\nreturn 1").expect("UTF-8 comment must lex cleanly");
    assert!(tokens.iter().any(|t| matches!(t.kind, TokenKind::Int(1))));
}

#[test]
fn utf8_string_literals_preserve_exact_unicode_without_mojibake() {
    let tokens = tokenize("\"café\" \"hello 🌍 € 日本語\"").expect("lex UTF-8 strings");
    let strings: Vec<String> = tokens
        .into_iter()
        .filter_map(|t| match t.kind {
            TokenKind::Str(s) => Some(s),
            _ => None,
        })
        .collect();
    assert_eq!(strings, vec!["café".to_string(), "hello 🌍 € 日本語".to_string()]);
    assert_ne!(strings[0], "cafÃ©");
}

#[test]
fn full_u64_max_and_i64_min_literals_parse_and_check() {
    let ok_src = r#"
function u64Max() returns UInt64
do
  return 18446744073709551615
end

function i64Min() returns Int64
do
  return -9223372036854775808
end

function intMin() returns Int
do
  let x = -9223372036854775808
  return x
end

function matchExtremes(u: UInt64, s: Int64) returns Int
do
  match u
    case 18446744073709551615
      match s
        case -9223372036854775808
          return 1
        else
          return 2
      end
    else
      return 3
  end
end
"#;
    let module = parse_module(ok_src).expect("parse extreme 64-bit literals");
    check_module(&module).expect("extreme 64-bit literals must type-check");

    for (label, bad) in [
        ("u64_max_in_int", "function f() returns Int do\n  return 18446744073709551615\nend"),
        ("u64_overflow", "function f() returns UInt64 do\n  return 18446744073709551616\nend"),
        ("i64_underflow", "function f() returns Int64 do\n  return -9223372036854775809\nend"),
    ] {
        let m = parse_module(bad).expect(label);
        let err = check_module(&m).expect_err(label);
        assert!(
            err.diagnostics.iter().any(|d| d.message.contains("out of range")),
            "{label}: {:?}",
            err.diagnostics
        );
    }
}

#[test]
fn parser_enforces_depth_limit_and_handles_long_flat_chains() {
    let open = "(".repeat(300);
    let close = ")".repeat(300);
    let deep_parens = format!("function f() returns Int do\n  return {open}1{close}\nend");
    let err_parens = parse_module(&deep_parens).expect_err("300 nested parens must fail cleanly");
    assert!(err_parens.message.contains("nesting depth"), "got: {}", err_parens.message);

    let deep_not = format!("function f() returns Bool do\n  return {}true\nend", "not ".repeat(300));
    let err_not = parse_module(&deep_not).expect_err("300 nested not must fail cleanly");
    assert!(err_not.message.contains("nesting depth"), "got: {}", err_not.message);

    let deep_ty = format!(
        "function f(x: {}Int{}) returns Int do\n  return 0\nend",
        "Option<".repeat(300),
        ">".repeat(300)
    );
    let err_ty = parse_module(&deep_ty).expect_err("300 nested types must fail cleanly");
    assert!(err_ty.message.contains("nesting depth"), "got: {}", err_ty.message);

    let deep_if = format!(
        "function f() returns Int do\n{}  return 1\n{}end",
        "  if true\n".repeat(300),
        "  end\n".repeat(300)
    );
    let err_if = parse_module(&deep_if).expect_err("300 nested ifs must fail cleanly");
    assert!(err_if.message.contains("nesting depth"), "got: {}", err_if.message);

    // Moderate flat chains within MAX_PARSE_DEPTH still parse and type-check cleanly
    let ok_sum = std::iter::repeat_n("1", 50).collect::<Vec<_>>().join(" + ");
    let ok_src = format!("function f() returns Int do\n  return {ok_sum}\nend");
    let parsed_ok = parse_module(&ok_src).expect("50-term `+` chain must parse cleanly");
    check_module(&parsed_ok).expect("50-term `+` chain must type-check cleanly");

    // 500-term left-associative chains must fail cleanly at MAX_PARSE_DEPTH without overflowing stack
    let long_add = std::iter::repeat_n("1", 500).collect::<Vec<_>>().join(" + ");
    let long_and = std::iter::repeat_n("true", 500).collect::<Vec<_>>().join(" and ");
    let long_field = format!("r{}", ".a".repeat(500));
    let long_cast = format!("x{}", " as Int".repeat(500));
    let combo_cast_add = format!("x{}{}", " as Int".repeat(80), " + 1".repeat(80));
    let combo_field_add = format!("r{}{}", ".a".repeat(65), " + 1".repeat(65));
    let combo_paren = format!("(x{}){}", " as Int".repeat(80), " + 1".repeat(80));
    for (label, src) in [
        ("add_chain_500", format!("function f() returns Int do\n  return {long_add}\nend")),
        ("and_chain_500", format!("function f() returns Bool do\n  return {long_and}\nend")),
        ("field_chain_500", format!("function f(r: Int) returns Int do\n  return {long_field}\nend")),
        ("cast_chain_500", format!("function f(x: Int) returns Int do\n  return {long_cast}\nend")),
        ("combo_cast_add_160", format!("function f(x: Int) returns Int do\n  return {combo_cast_add}\nend")),
        ("combo_field_add_130", format!("function f(r: Int) returns Int do\n  return {combo_field_add}\nend")),
        ("combo_paren_160", format!("function f(x: Int) returns Int do\n  return {combo_paren}\nend")),
    ] {
        let err = parse_module(&src).expect_err(label);
        assert!(err.message.contains("nesting depth"), "{label}: got {}", err.message);
    }
}

#[test]
fn rejects_unknown_effect_names_and_non_finite_float_literals() {
    let typo_src = "function leak(s: Secret<Int>) returns Unit effects [loog] do\n  return\nend";
    let perr = parse_module(typo_src).expect_err("unknown effect typo must fail parsing");
    assert!(perr.message.contains("unknown effect `loog`"), "got: {}", perr.message);

    // Also verify direct AST construction cannot smuggle an unknown effect past the checker
    let mut bad_effs = BTreeSet::new();
    bad_effs.insert("loog".to_string());
    let sp = Span::new(1, 1);
    let ast_mod = Module {
        items: vec![Item::Fn(FnDecl {
            sig: FnSig {
                is_unsafe: false,
                is_ghost: false, gpu_stage: None, link_name: None,
                type_params: Vec::new(),
                namespace: Vec::new(),
                visibility: sal_core::Visibility::Public,
                name: "smuggled".to_string(),
                params: vec![],
                ret: TypeExpr::unit(),
                effects: EffectSet { effects: bad_effs },
                span: sp,
            },
            export_name: None, contracts: vec![],
            body: vec![Stmt::Return { value: None, span: sp }],
            target_overrides: Vec::new(),
        })],
    };
    let cerr = check_module(&ast_mod).expect_err("checker must reject unknown effect");
    assert!(cerr.diagnostics.iter().any(|d| d.message.contains("unknown effect `loog`")));

    // Non-finite float literals rejected in lexer
    for bad_float in [
        "1e999",
        "1.0e999",
        "1E309",
        &format!("{}.0", "9".repeat(400)),
    ] {
        let ferr = tokenize(bad_float).expect_err(bad_float);
        assert!(ferr.message.contains("overflow"), "{bad_float}: {}", ferr.message);
    }

    // Float32 overflow rejected in checker
    let f32_bad = parse_module("function f() returns Float32 do\n  return 1e50\nend")
        .expect("parse f32 overflow");
    let f32_err = check_module(&f32_bad).expect_err("1e50 overflows Float32");
    assert!(f32_err.diagnostics.iter().any(|d| d.message.contains("Float32")));

    // Verify finite scientific float literals still work
    let ok_sci = parse_module("function f() returns Float do\n  return 1.5e2\nend").expect("parse sci");
    check_module(&ok_sci).expect("finite scientific float literal checks cleanly");

    // Suppress unused import warning on Expr by checking a folded negative IntLit
    let neg_mod = parse_module("function n() returns Int do\n  return -42\nend").expect("parse neg");
    if let Item::Fn(f) = &neg_mod.items[0] {
        assert!(matches!(f.body[0], Stmt::Return { value: Some(Expr::IntLit(-42, _)), .. }));
    }
}

#[test]
fn continuation_line_binary_operators_preserve_precedence_and_statement_boundaries() {
    let ok_src = r#"
function multilineMath(a: Int, b: Int, c: Int, d: Int) returns Int
  requires a > 0
    and b > 0
    or c == 0
do
  let leading: Int = a
    + b
    * c
    + d / 2
    % 3
  let trailing: Int = a +
    b -
    c *
    d
  let parenSub: Int = (
    leading
    - trailing
    + 1
  )
  if a > 0
    and b >= 0
    return parenSub
      + a
      + b
  end
  return parenSub
end

function helper(x: Int) returns Int
do
  return x
end

function unaryMinusStartsNewStatement(flag: Bool, x: Int) returns Int
do
  if flag
    -helper(x)
  end
  let keep: Int = x
  -helper(keep)
  return keep
end
"#;
    let module = parse_module(ok_src).expect("parse multiline binary operators");
    check_module(&module).expect("multiline binary operators must type-check");

    // Verify exact AST for `if flag\n  -helper(x)\nend` (flag is NOT `flag - helper(x)`)
    let Some(Item::Fn(unary_fn)) = module.items.iter().find(|i| matches!(i, Item::Fn(f) if f.sig.name == "unaryMinusStartsNewStatement")) else {
        panic!("missing unaryMinusStartsNewStatement");
    };
    assert_eq!(unary_fn.body.len(), 4, "expected if, let, unary expr stmt, return");
    assert!(
        matches!(
            &unary_fn.body[0],
            Stmt::If {
                cond: Expr::Var(name, _),
                then_body,
                ..
            } if name == "flag" && matches!(then_body.as_slice(), [Stmt::Expr { expr: Expr::Unary { .. }, .. }])
        ),
        "leading `-` on new statement line inside `if` must remain unary statement, got: {:?}",
        unary_fn.body[0]
    );
    assert!(
        matches!(
            &unary_fn.body[2],
            Stmt::Expr {
                expr: Expr::Unary { .. },
                ..
            }
        ),
        "leading `-` after `let` must remain separate unary statement, got: {:?}",
        unary_fn.body[2]
    );

    // Verify pretty-print roundtrip stays 100% stable
    let formatted = sal_core::pretty_print_module(&module);
    let reparsed = parse_module(&formatted).expect("reparse formatted multiline module");
    check_module(&reparsed).expect("reparsed multiline module must type-check");
    assert_eq!(sal_core::pretty_print_module(&reparsed), formatted);

    // Verify exact precedence of `a + b * c + d / 2 % 3`
    assert!(
        formatted.contains("let leading: Int = a + b * c + d / 2 % 3"),
        "expected preserved precedence, got:\n{formatted}"
    );
    assert!(
        formatted.contains("let parenSub: Int = leading - trailing + 1"),
        "expected parenthesized multiline subtraction, got:\n{formatted}"
    );
}

#[test]
fn wide_literal_boundaries() {
    for (ty, literal, valid) in [
        ("Int128", i128::MIN.to_string(), true),
        ("Int128", i128::MAX.to_string(), true),
        ("Int128", (1_u128 << 127).to_string(), false),
        ("UInt128", u128::MAX.to_string(), true),
        ("UInt128", format!("0x{:x}", u128::MAX), true),
        ("UInt128", "-1".into(), false),
        ("UInt64", u128::MAX.to_string(), false),
        ("Int", u128::MAX.to_string(), false),
    ] {
        let src = format!("function f() returns {ty}\n  return {literal}\nend");
        let module = parse_module(&src).expect("parse magnitude");
        assert_eq!(check_module(&module).is_ok(), valid, "{src}");
    }
    for invalid in ["340282366920938463463374607431768211456", "-170141183460469231731687303715884105729"] {
        assert!(parse_module(&format!("function f() returns Int128\n return {invalid}\nend")).is_err());
    }
}

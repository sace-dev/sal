use sal_core::ast::CallArg;
use sal_core::{
    CheckError, EffectSet, Expr, FnDecl, FnSig, Item, Module, Param, ParamMode, Span, Stmt,
    SymbolRef, SymbolRefKind, TokenKind, TypeExpr, check_module, extract_contract, extract_refs,
    parse_module, pretty_print_item, tokenize,
};

fn has_diag(err: &CheckError, needle: &str) -> bool {
    err.diagnostics.iter().any(|d| d.message.contains(needle))
}

#[test]
fn valid_examples_pass() {
    let bank = include_str!("../../../examples/bank.sal");
    let m = parse_module(bank).expect("parse bank.sal");
    check_module(&m).expect("check bank.sal");

    let plc = include_str!("../../../examples/plc_interlock.sal");
    let m2 = parse_module(plc).expect("parse plc_interlock.sal");
    check_module(&m2).expect("check plc_interlock.sal");

    let hmi = include_str!("../../../examples/hmi_demo.sal");
    let m3 = parse_module(hmi).expect("parse hmi_demo.sal");
    check_module(&m3).expect("check hmi_demo.sal");
}

#[test]
fn pure_by_default_allows_omitting_effects_none() {
    let src = r#"
function add(a: Int, b: Int) returns Int
do
  return a + b
end
"#;
    let m = parse_module(src).expect("parse pure-by-default function");
    check_module(&m).expect("pure-by-default function checks cleanly");
}

#[test]
fn habit_aware_diagnostics_guide_agents() {
    let err_brace = parse_module("function f() returns Int { return 1 }").unwrap_err();
    assert!(err_brace.message.contains("do ... end"), "got: {}", err_brace.message);

    let err_struct = parse_module("struct Foo\n  x: Int\nend").unwrap_err();
    assert!(err_struct.message.contains("record"), "got: {}", err_struct.message);

    let err_import = parse_module("import foo").unwrap_err();
    assert!(err_import.message.contains("no `import`"), "got: {}", err_import.message);

    let err_semi = parse_module("function f() returns Int do\n  return 1;\nend").unwrap_err();
    assert!(err_semi.message.contains("no semicolons"), "got: {}", err_semi.message);
}

#[test]
fn rejects_unit_mismatch() {
    let src = r#"
unit Cents: Int
unit Millis: Int

function bad() returns Int
do
  let x = 10 Cents + 5 Millis
  return 0
end
"#;
    let m = parse_module(src).expect("parse");
    let err = check_module(&m).expect_err("must reject Cents + Millis");
    assert!(has_diag(&err, "mismatched types `Cents` and `Millis`"), "{:?}", err.diagnostics);
}

#[test]
fn rejects_mvs_aliasing() {
    let src = r#"
record Account
  balance: Int
end

function swap(edit a: Account, edit b: Account) returns Int
do
  return 0
end

function bad() returns Int
do
  var account = Account(balance: 100)
  return swap(edit account, edit account)
end
"#;
    let m = parse_module(src).expect("parse");
    let err = check_module(&m).expect_err("must reject aliasing `edit account, edit account`");
    assert!(has_diag(&err, "MVS aliasing violation"), "{:?}", err.diagnostics);
}

#[test]
fn rejects_effect_violation() {
    let src = r#"
function writeDisk(x: Int) returns Int
  effects [io]
do
  return x
end

function pureHelper(x: Int) returns Int
do
  return writeDisk(x)
end
"#;
    let m = parse_module(src).expect("parse");
    let err = check_module(&m).expect_err("must reject pure calling io");
    assert!(has_diag(&err, "effect violation"), "{:?}", err.diagnostics);
}

#[test]
fn rejects_dropped_linear_must_value_and_use_after_move() {
    let src_drop = r#"
must record Ticket
  id: Int
end

function commit(take ticket: Ticket) returns Int
  effects [io]
do
  return 0
end

function badDrop(flag: Bool) returns Int
  effects [io]
do
  let t = Ticket(id: 42)
  if flag
    return commit(take t)
  end
  return 1
end
"#;
    let m = parse_module(src_drop).expect("parse");
    let err = check_module(&m).expect_err("must reject leaked linear `must` value");
    assert!(has_diag(&err, "linear `must` value `t: Ticket`"), "{:?}", err.diagnostics);

    let src_uam = r#"
must record Ticket
  id: Int
end

function commit(take ticket: Ticket) returns Int
  effects [io]
do
  return 0
end

function badUseAfterMove() returns Int
  effects [io]
do
  let t = Ticket(id: 1)
  let first = commit(take t)
  return commit(take t)
end
"#;
    let m2 = parse_module(src_uam).expect("parse");
    let err2 = check_module(&m2).expect_err("must reject use-after-move");
    assert!(has_diag(&err2, "use of moved value `t`"), "{:?}", err2.diagnostics);
}

#[test]
fn rejects_secret_leak_to_log() {
    let src = r#"
function logSecret(secret: Secret<String>) returns Unit
  effects [log]
do
  return
end

function badLeak(apiKey: Secret<String>) returns Unit
  effects [log]
do
  logSecret(apiKey)
  return
end
"#;
    let m = parse_module(src).expect("parse");
    let err = check_module(&m).expect_err("must reject Secret flowing to log");
    assert!(has_diag(&err, "information-flow violation"), "{:?}", err.diagnostics);
}

#[test]
fn rejects_non_exhaustive_match() {
    let src = r#"
choice Color
  Red
  Green
  Blue
end

function code(color: Color) returns Int
do
  match color
    case Red
      return 1
    case Green
      return 2
  end
  return 0
end
"#;
    let m = parse_module(src).expect("parse");
    let err = check_module(&m).expect_err("must reject missing Blue arm");
    assert!(has_diag(&err, "missing variant `Blue`"), "{:?}", err.diagnostics);
}

#[test]
fn lexes_extern_and_try_keywords_and_preserves_hints() {
    let tokens = tokenize("extern function f() returns Int effects [ffi]\ntry x").expect("tokenize");
    let kinds: Vec<TokenKind> = tokens.into_iter().map(|t| t.kind).collect();
    assert!(kinds.contains(&TokenKind::Extern));
    assert!(kinds.contains(&TokenKind::Function));
    assert!(kinds.contains(&TokenKind::Returns));
    assert!(kinds.contains(&TokenKind::Try));

    assert!(tokenize("a && b").unwrap_err().message.contains("and"));
    assert!(tokenize("a || b").unwrap_err().message.contains("or"));
    assert!(tokenize("!a").unwrap_err().message.contains("not"));
    assert!(tokenize("&x").unwrap_err().message.contains("read"));
}

#[test]
fn extern_fn_item_metadata_contract_and_typecheck() {
    let sp = Span::new(1, 1);
    let sig = FnSig {
        is_unsafe: false,
        is_ghost: false, gpu_stage: None, link_name: None,
        type_params: Vec::new(),
        namespace: Vec::new(),
        visibility: sal_core::Visibility::Public,
        name: "c_abs".to_string(),
        params: vec![Param { mode: ParamMode::Read, name: "x".to_string(), ty: TypeExpr::named("Int"), default: None, span: sp }],
        ret: TypeExpr::named("Int"),
        effects: EffectSet { effects: ["ffi".to_string()].into_iter().collect() },
        span: sp,
    };
    let ext = Item::ExternFn(sig);
    assert_eq!(ext.name(), "c_abs");
    assert_eq!(ext.kind_name(), "extern_fn");
    assert_eq!(ext.namespace(), "value");
    assert_eq!(ext.span(), sp);
    assert_eq!(pretty_print_item(&ext), "extern function c_abs(x: Int) returns Int effects [ffi]\n");
    assert_eq!(extract_contract(&ext).surface, "extern function c_abs(x: Int) returns Int effects [ffi]");

    let caller = Item::Fn(FnDecl {
        sig: FnSig {
            is_unsafe: false,
            is_ghost: false, gpu_stage: None, link_name: None,
            type_params: Vec::new(),
            namespace: Vec::new(),
            visibility: sal_core::Visibility::Public,
            name: "useAbs".to_string(),
            params: vec![],
            ret: TypeExpr::named("Int"),
            effects: EffectSet { effects: ["ffi".to_string()].into_iter().collect() },
            span: sp,
        },
        export_name: None, contracts: vec![],
        body: vec![Stmt::Return {
            value: Some(Expr::Call {
                callee: "c_abs".to_string(),
                args: vec![CallArg { mode: ParamMode::Read, name: None, expr: Expr::IntLit(-7, sp), span: sp }],
                span: sp,
                type_args: Vec::new(),
            }),
            span: sp,
        }],
        target_overrides: Vec::new(),
    });
    check_module(&Module { items: vec![ext, caller] }).expect("extern function callable");
}

#[test]
fn try_expr_unwraps_result_and_option_and_rejects_plain_type() {
    let sp = Span::new(1, 1);
    let make_fn = |param_ty: TypeExpr, ret_ty: TypeExpr| {
        Item::Fn(FnDecl {
            sig: FnSig {
                is_unsafe: false,
                is_ghost: false, gpu_stage: None, link_name: None,
                type_params: Vec::new(),
                namespace: Vec::new(),
                visibility: sal_core::Visibility::Public,
                name: "unwrapIt".to_string(),
                params: vec![Param { mode: ParamMode::Read, name: "v".to_string(), ty: param_ty, default: None, span: sp }],
                ret: ret_ty,
                effects: EffectSet::none(),
                span: sp,
            },
            export_name: None, contracts: vec![],
            body: vec![
                Stmt::Let {
                    mutable: false, name: "unwrapped".to_string(), ty: Some(TypeExpr::named("Int")),
                    value: Expr::Try { expr: Box::new(Expr::Var("v".to_string(), sp)), span: sp }, span: sp,
                },
                Stmt::Return { value: Some(Expr::Var("v".to_string(), sp)), span: sp },
            ],
            target_overrides: Vec::new(),
        })
    };
    let res_ty = TypeExpr::Generic { name: "Result".to_string(), args: vec![TypeExpr::named("Int"), TypeExpr::named("String")] };
    let res_fn = make_fn(res_ty.clone(), res_ty.clone());
    assert!(pretty_print_item(&res_fn).contains("= try v"));
    check_module(&Module { items: vec![res_fn] }).expect("try Result<Int, String> in Result fn");
    let opt_ty = TypeExpr::Generic { name: "Option".to_string(), args: vec![TypeExpr::named("Int")] };
    check_module(&Module { items: vec![make_fn(opt_ty.clone(), opt_ty)] }).expect("try Option<Int> in Option fn");
    let err_ret = check_module(&Module { items: vec![make_fn(res_ty, TypeExpr::named("Int"))] }).expect_err("reject try Result in Int fn");
    assert!(has_diag(&err_ret, "requires enclosing function"), "{:?}", err_ret.diagnostics);
    let err = check_module(&Module { items: vec![make_fn(TypeExpr::named("Int"), TypeExpr::named("Int"))] }).expect_err("must reject try Int");
    assert!(has_diag(&err, "`try` requires"), "{:?}", err.diagnostics);
    let ext_with_ref = Item::ExternFn(FnSig { is_unsafe: false, is_ghost: false, gpu_stage: None, link_name: None, type_params: Vec::new(), namespace: Vec::new(), visibility: sal_core::Visibility::Public, name: "custom".to_string(), params: vec![], ret: TypeExpr::named("Cents"), effects: EffectSet::none(), span: sp });
    assert!(extract_refs(&ext_with_ref).contains(&SymbolRef { name: "Cents".to_string(), kind: SymbolRefKind::TypeRef }));
}

#[test]
fn parses_and_checks_extern_fn_and_try_expr() {
    let ok_src = "extern function c_read(fd: Int) returns Int effects [ffi]\n\
function useFfi(fd: Int) returns Int effects [ffi] do\n  return c_read(fd)\nend\n\
function unwrapResult(res: Result<Int, String>) returns Result<Int, String> do\n  let x: Int = try res\n  return res\nend\n\
function unwrapOption(opt: Option<Int>) returns Option<Int> do\n  let y: Int = try opt\n  return opt\nend\n";
    let m = parse_module(ok_src).expect("parse extern function & try");
    assert_eq!(m.items[0].kind_name(), "extern_fn");
    check_module(&m).expect("extern function with [ffi] and try expr check cleanly");
    let bad_ffi = "extern function c_read(fd: Int) returns Int effects [ffi]\nfunction pureBad(fd: Int) returns Int do\n  return c_read(fd)\nend\n";
    let err = check_module(&parse_module(bad_ffi).expect("parse")).expect_err("pure calling ffi");
    assert!(has_diag(&err, "missing effects [ffi]"), "{:?}", err.diagnostics);
    let bad_try = "function badTry(x: Int) returns Int do\n  return try x\nend\n";
    let err2 = check_module(&parse_module(bad_try).expect("parse")).expect_err("try on Int");
    assert!(has_diag(&err2, "`try` requires"), "{:?}", err2.diagnostics);
    let bad_try_ret = "function badTryRet(opt: Option<Int>) returns Int do\n  return try opt\nend\n";
    let err3 = check_module(&parse_module(bad_try_ret).expect("parse")).expect_err("try Option in Int fn");
    assert!(has_diag(&err3, "requires enclosing function"), "{:?}", err3.diagnostics);
}

#[test]
fn checks_builtins_collections_strings_io_and_types() {
    let ok_src = r#"
function exercise(text: String, raw: Bytes, items: List<Int>, lookup: Map<String, Int>) returns Int
  effects [alloc, io]
do
  let list = listNew()
  listPush(list, 10)
  listSet(list, 0, listGet(list, 0) + listLength(list))
  let pool = poolNew()
  let id = poolAlloc(pool, 7)
  poolSet(pool, id, poolGet(pool, id) + poolLength(pool))
  let table = mapNew()
  mapSet(table, 1, 99)
  let hasEntry = mapHas(table, 1)
  let mapValue = mapGet(table, 1) + mapLength(table)
  let combined = stringConcat(stringSlice(text, 0, 1), text)
  let equal = stringEquals(text, combined)
  let total = stringLength(combined) + stringByteAt(combined, 0) + mapValue
  printText(combined)
  return printInt(total)
end
"#;
    let m = parse_module(ok_src).expect("parse builtins");
    check_module(&m).expect("all builtins check with [alloc, io]");
    assert!(extract_refs(&m.items[0]).iter().all(|r| r.kind != SymbolRefKind::TypeRef));

    let pure_str = "function checkStrings(a: String, b: String) returns Bool do\n  return stringEquals(a, b) and stringLength(a) == stringByteAt(b, 0)\nend\n";
    check_module(&parse_module(pure_str).expect("parse")).expect("pure string builtins");

    let bad_alloc = "function pureList() returns Int do\n  return listNew()\nend\n";
    let err = check_module(&parse_module(bad_alloc).expect("parse")).expect_err("reject alloc in pure");
    assert!(has_diag(&err, "missing effects [alloc]"), "{:?}", err.diagnostics);

    let bad_io = "function purePrint() returns Int do\n  return printInt(1)\nend\n";
    let err2 = check_module(&parse_module(bad_io).expect("parse")).expect_err("reject io in pure");
    assert!(has_diag(&err2, "missing effects [io]"), "{:?}", err2.diagnostics);
}

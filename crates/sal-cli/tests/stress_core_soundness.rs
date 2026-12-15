//! Regression tests for stress-test wave 1 findings in the `sal-core` checker, lexer and
//! parser (`/tmp/sal_stress/app_*`). Each finding has a rejection test for the exploit and an
//! acceptance test for the valid code around it:
//! P0-02 generic `edit` linearity, P0-03 unit casts, P0-04 built-in type names, P0-05 legacy
//! `Int` container handles, P0-06 effects of stored closures, P0-07 / P1-20 specification
//! purity, P0-08 lone `\r` line ends, P1-06 namespaced destructuring, P1-15 `asSlice` of
//! untyped literals, P1-16 float `%`, P1-24 linear lexing and parsing, P2-05 stable
//! destructuring names, V2 App 6 P1-A Unicode line breaks, final audit P1-A2 `Own` copies.

use sal_core::ast::{ContractClause, Item, Stmt};
use sal_core::{check_module, parse_module};
use std::fs;
use std::process::Command;
use std::time::{Duration, Instant};

const TOK: &str = "must record Tok\n  id: Int\nend\nfunction consume(take t: Tok) returns Int\n  let Tok(id: v) = take t\n  return v\nend\n";

fn diags(src: &str) -> Vec<String> {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    match check_module(&module) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| format!("{}:{} {}", d.line, d.col, d.message)).collect(),
    }
}

fn check_ok(src: &str) {
    let found = diags(src);
    assert!(found.is_empty(), "expected OK, got {found:#?}\n{src}");
}

fn check_err(src: &str, needle: &str) {
    let found = diags(src);
    assert!(found.iter().any(|d| d.contains(needle)), "expected `{needle}`, got {found:#?}\n{src}");
}

#[test]
fn p0_02_generic_read_edit_params_never_take_linear_instantiations() {
    let forge = "function forge<a>(edit w: a) returns a\n  return w\nend\n";
    let sink = "function sink<a>(edit w: a, take x: a) returns Int\n  return 0\nend\n";
    let clobber = "function clobber<a>(edit w: a, take x: a) returns Int\n  w = x\n  return 0\nend\n";
    let needle = "cannot be the linear type";
    check_err(&format!("{TOK}{forge}function f() returns Int\n  let mut t = Tok(id: 7)\n  let c = forge(edit t)\n  return consume(take t) + consume(take c)\nend\n"), needle);
    check_err(&format!("{TOK}{sink}function f() returns Int\n  let mut k = Tok(id: 1)\n  let l = Tok(id: 2)\n  let _ = sink(edit k, take l)\n  return consume(take k)\nend\n"), needle);
    check_err(&format!("{TOK}{clobber}function f() returns Int\n  let mut k = Tok(id: 1)\n  let o = Tok(id: 2)\n  let _ = clobber(edit k, take o)\n  return consume(take k)\nend\n"), needle);
    check_err(
        &format!("{TOK}{forge}function f() returns Int\n  let t = Tok(id: 5)\n  let mut k = function() returns Int do\n    return consume(take t)\n  end\n  let k2 = forge(edit k)\n  return k() + k2()\nend\n"),
        "cannot be the linear type `FnOnce",
    );
    // Copyable instantiations and `take`-only generics over linear values stay valid.
    check_ok(&format!("{forge}{clobber}function f() returns Int\n  let mut n = 3\n  let c = forge(edit n)\n  let _ = clobber(edit n, take c)\n  return n\nend\n"));
    check_ok(&format!("{TOK}function keep<a>(take x: a) returns a\n  return x\nend\nfunction f() returns Int\n  let t = Tok(id: 1)\n  let u = keep(take t)\n  return consume(take u)\nend\n"));
}

#[test]
fn p0_03_units_never_cast_into_other_units() {
    let units = "unit Meters: Int\nunit Seconds: Int\nunit Ticks: Int8\nunit Dollars: Decimal\nunit Cents: Int\n";
    let needle = "distinct units never mix";
    check_err(&format!("{units}function f(m: Meters) returns Seconds\n  return m as Seconds\nend\n"), needle);
    check_err(&format!("{units}function f(m: Meters) returns Ticks\n  return m as Ticks\nend\n"), needle);
    check_err(&format!("{units}function f(d: Dollars) returns Cents\n  return d as Cents\nend\n"), needle);
    check_ok(&format!(
        "{units}function f(m: Meters) returns Seconds\n  return (m as Int) as Seconds\nend\nfunction g(n: Int) returns Meters\n  return n as Meters\nend\nfunction h(m: Meters) returns Float64\n  return m as Float64\nend\n"
    ));
}

#[test]
fn p0_04_top_level_types_cannot_take_builtin_names() {
    let needle = "cannot reuse the name of the built-in type";
    check_err("record Secret<a>\n  v: a\nend\nfunction f(n: Int) returns Int\n  let s = secret(n)\n  return s.v\nend\n", needle);
    check_err("record Int64\n  text: String\nend\n", needle);
    check_err("choice Option<a>\n  Nothing\nend\n", needle);
    check_err("unit Float32: Int\n", needle);
    check_err("record FnOnce\n  x: Int\nend\n", needle);
    check_ok("namespace a\n  record Option\n    x: Int\n  end\nend\nfunction f(o: Option<Int>) returns Int\n  return 0\nend\n");
}

#[test]
fn p0_05_raw_int_values_cannot_stand_for_container_handles() {
    let needle = "a raw `Int` could forge or alias";
    check_err("function spy(k: Int) returns Int\n  return listGet(k, 0)\nend\n", needle);
    check_err("function f(n: Int) returns Int effects [alloc]\n  let probe = listNew()\n  return listGet(probe - 1, 0)\nend\n", needle);
    check_err("function mk() returns Int effects [alloc]\n  return listNew()\nend\nfunction f() returns Int effects [alloc]\n  let xs = mk()\n  return listLength(xs)\nend\n", needle);
    check_err("function f() returns Int effects [alloc]\n  let mut xs = listNew()\n  return listLength(xs)\nend\n", needle);
    check_err("function f() returns Int effects [alloc]\n  let xs = listNew()\n  return mapLength(xs)\nend\n", needle);
    check_err("function f() returns Int effects [alloc]\n  let xs = listNew()\n  let n = listPush(xs, 1)\n  return listLength(n)\nend\n", needle);
    check_ok(
        "function f() returns Int effects [alloc]\n  let xs = listNew()\n  let ys = xs\n  let n = listPush(ys, 4)\n  let m = mapNew()\n  let k = mapSet(m, 1, 2)\n  let c = function() returns Int do\n    return listLength(xs)\n  end\n  return listGet(xs, 0) + mapGet(m, 1) + n + k + c()\nend\n",
    );
    // A `read` container is the caller's storage (stress wave 2B P0-14b): it is never mutated.
    check_err("function f(xs: List<Int>) returns Int effects [alloc]\n  let n = listPush(xs, 1)\n  return listGet(xs, 0) + n\nend\n", "cannot mutate read-only `xs");
}

#[test]
fn p0_06_containers_store_closures_only_within_their_element_effects() {
    let io_cb = "function(v: Int) returns Int effects [io] do\n    return printInt(v)\n  end";
    let head = "function f() returns Int effects [alloc, io]\n";
    let needle = "expects `Fn(Int) returns Int`, got `Fn(Int) returns Int effects [io]`";
    for (setup, call) in [
        ("let xs: List<Fn(Int) returns Int> = listNew()", format!("listPush(xs, {io_cb})")),
        ("let xs: List<Fn(Int) returns Int> = listNew()", format!("listSet(xs, 0, {io_cb})")),
        ("let xs: Map<Int, Fn(Int) returns Int> = mapNew()", format!("mapSet(xs, 1, {io_cb})")),
        ("let xs: Queue<Fn(Int) returns Int> = queueNew()", format!("queuePush(xs, {io_cb})")),
        ("let xs: Pool<Fn(Int) returns Int> = poolNew()", format!("poolAlloc(xs, {io_cb})")),
    ] {
        check_err(&format!("{head}  {setup}\n  let r = {call}\n  return 0\nend\n"), needle);
    }
    check_ok(&format!(
        "{head}  let xs: List<Fn(Int) returns Int effects [io]> = listNew()\n  let n = listPush(xs, {io_cb})\n  let g = listGet(xs, 0)\n  return g(n)\nend\n"
    ));
}

#[test]
fn p0_07_p1_20_specifications_are_pure() {
    let loud = "function loud(x: Int) returns Int\n  effects [io]\ndo\n  return printInt(x) + x\nend\n";
    let pure_msg = "specification expressions must be pure";
    check_err(&format!("{loud}function g(x: Int) returns Int\n  effects [io]\n  requires loud(x) > 0\ndo\n  return x\nend\n"), pure_msg);
    check_err(&format!("{loud}function g(x: Int) returns Int\n  effects [io]\n  ensures loud(result) == result\ndo\n  return x\nend\n"), pure_msg);
    check_err("function g(x: Int) returns Int\n  effects [alloc]\n  requires listLength(listNew<Int>()) == 0\ndo\n  return x\nend\n", pure_msg);
    check_err(
        "function bump(edit x: Int) returns Bool\n  x = x + 100\n  return true\nend\nfunction inc(edit x: Int) returns Int\n  ensures bump(edit x)\ndo\n  x = x + 1\n  return x\nend\n",
        "specification must be pure",
    );
    let callback = "specification cannot call or pass callback parameter `f`";
    check_err("function apply(f: Fn(Int) returns Int, x: Int) returns Int\n  requires f(x) == x\ndo\n  return f(x)\nend\n", callback);
    check_err(
        "function sum(f: Fn(Int) returns Int, n: Int) returns Int\n  var i = 0\n  while i < n\n    invariant f(i) >= 0\n    decreases n - i\n    i = i + 1\n  end\n  return i\nend\n",
        callback,
    );
    let parse = "function parse(x: Int) returns Result<Int, Int>\n  if x < 0\n    return Err(7)\n  end\n  return Ok(x)\nend\n";
    check_err(&format!("{parse}function f(x: Int) returns Result<Int, Int>\n  requires (try parse(x)) >= 0\ndo\n  return Ok(x + 1)\nend\n"), "no edit, take, try or closures");
    // Pure helpers, quantifiers and an allocating `old(...)` snapshot stay valid.
    check_ok(
        "function makeOwn() returns Own<Int> effects [alloc]\n  return own(1)\nend\nfunction sq(x: Int) returns Int\n  return x * x\nend\nfunction replaceBox(edit x: Own<Int>, n: Int) returns Int\n  effects [alloc]\n  requires sq(n) >= 0\n  ensures unbox(old(makeOwn())) == 1\ndo\n  x = own(2)\n  return unbox(x)\nend\n",
    );
}

fn first_fn(src: &str) -> sal_core::ast::FnDecl {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}"));
    module.items.into_iter().find_map(|item| match item {
        Item::Fn(f) => Some(f),
        _ => None,
    }).expect("a function")
}

#[test]
fn p0_08_a_lone_carriage_return_ends_lines_and_comments() {
    let f = first_fn("function withdraw(balance: Int, amount: Int) returns Int -- audited\r  requires amount > 0 and amount <= balance\ndo\n  return balance - amount\nend\n");
    assert!(matches!(f.contracts.as_slice(), [ContractClause::Requires(..)]), "{:?}", f.contracts);
    for src in ["function f() returns Int\r  return x\rend\r", "function f() returns Int\r\n  return x\r\nend\r\n"] {
        check_err(src, "2:10 unknown identifier `x`");
    }
    let err = parse_module("function f() returns String\n  return \"a\rb\"\nend\n").expect_err("raw CR in a string");
    assert!(err.message.contains("unterminated string literal"), "{err}");
}

#[test]
fn p1_06_namespaced_must_records_destructure_by_qualified_path() {
    let src = "namespace vault\n  must record KeyHandle\n    slot: Int\n    epoch: Int\n  end\nend\nfunction close(take h: vault::KeyHandle) returns Int\n  let vault::KeyHandle(slot, epoch) = take h\n  return slot + epoch\nend\n";
    check_ok(src);
    let printed = sal_core::pretty_print_module(&parse_module(src).expect("parse"));
    assert!(printed.contains("let vault::KeyHandle(slot, epoch) = take h"), "{printed}");
    check_ok(&printed);
}

#[test]
fn p1_15_p1_16_rejects_what_no_backend_lowers() {
    let first = "function first(s: Slice<UInt8>) returns Int\n  return sliceGet(s, 0) as Int\nend\n";
    check_err(&format!("{first}function f() returns Int\n  return first(asSlice([3, 65, 2]))\nend\n"), "cannot view them as `UInt8`");
    check_ok(&format!(
        "{first}function f() returns Int\n  let xs: Array<UInt8, 3> = [3, 65, 2]\n  return first(asSlice(xs)) + first(asSlice([3 as UInt8, 65 as UInt8]))\nend\nfunction g(s: Slice<Int>) returns Int\n  return sliceGet(s, 0)\nend\nfunction h() returns Int\n  return g(asSlice([3, 65, 2]))\nend\n"
    ));
    check_err("function f(a: Float64) returns Float64\n  return a % 360.0\nend\n", "operator `%` is not supported on floating-point");
    check_err("unit Ratio: Float32\nfunction f(a: Ratio, b: Ratio) returns Ratio\n  return a % b\nend\n", "operator `%` is not supported on floating-point");
    check_ok("function f(a: Int, b: Int32) returns Int32\n  return ((a % 7) as Int32) % b\nend\n");
}

#[test]
fn p1_24_lexing_and_parsing_stay_linear() {
    let semis = format!("function f() returns Int\n  let a = [{}]\n  return 0\nend\n", ";".repeat(200_000));
    let started = Instant::now();
    assert!(parse_module(&semis).is_err());
    assert!(started.elapsed() < Duration::from_secs(5), "`;` lexing took {:?}", started.elapsed());
    let cmps = format!("function f(a: Int) returns Int\n  let x = [{}a<a]\n  return 0\nend\n", "a<a, ".repeat(60_000));
    let started = Instant::now();
    assert!(parse_module(&cmps).is_ok());
    assert!(started.elapsed() < Duration::from_secs(5), "`a<b` lookahead took {:?}", started.elapsed());
    // Comparisons with a late `>` stay bounded too, and call type arguments still parse.
    let late = format!("function f(a: Int) returns Bool\n  let x = [{}a>a]\n  return true\nend\n", "a<a, ".repeat(30_000));
    let started = Instant::now();
    assert!(parse_module(&late).is_ok());
    assert!(started.elapsed() < Duration::from_secs(5), "late `>` lookahead took {:?}", started.elapsed());
    check_ok("function id<a>(x: a) returns a\n  return x\nend\nfunction f(b: Int) returns Bool\n  let xs = [id<Int>(3), id<Int>(b)]\n  return b<b or xs[0] > 1\nend\n");
}

fn take_names(src: &str) -> Vec<String> {
    first_fn(src).body.iter().filter_map(|s| match s {
        Stmt::Let { name, .. } if name.starts_with('$') => Some(name.clone()),
        _ => None,
    }).collect()
}

#[test]
fn p2_05_destructuring_names_do_not_depend_on_token_offsets() {
    let canonical = "must record W\n  a: Int\n  b: Int\nend\nfunction close(take w: W) returns Int\n  effects none\ndo\n  let W(a: _, b) = take w\n  return b\nend\n";
    let loose = "must record W\n  a: Int\n  b: Int\nend\n\n\n\nfunction close(take w: W) returns Int\n  let W(a: _, b) = take w\n  return b\nend\n";
    assert_eq!(take_names(canonical), take_names(loose));
    assert_eq!(take_names(loose), ["$take0", "$ignore1"]);
    let dir = std::env::temp_dir().join(format!("sal_stress_core_fmt_{}", std::process::id()));
    fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("destructure.sal");
    fs::write(&path, loose).expect("write");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("fmt").arg(&path).output().expect("run sal fmt");
    assert!(out.status.success(), "sal fmt failed: {}", String::from_utf8_lossy(&out.stderr));
    let formatted = fs::read_to_string(&path).expect("read back");
    assert!(formatted.contains("let W(a: _, b) = take w"), "{formatted}");
    let _ = fs::remove_dir_all(&dir);
}

/// V2 App 6 P1-A: every other ASCII / Unicode line break (VT, FF, FS, GS, RS, NEL, LS, PS) ends
/// a `--` comment, a line and a string like `\n` and a lone `\r` (P0-08): no comment hides a
/// clause an editor or terminal shows on its own line.
#[test]
fn v2_app6_p1_a_unicode_line_breaks_end_comments_and_lines() {
    for brk in ['\u{0b}', '\u{0c}', '\u{1c}', '\u{1d}', '\u{1e}', '\u{85}', '\u{2028}', '\u{2029}'] {
        let f = first_fn(&format!("function withdraw(balance: Int, amount: Int) returns Int -- audited{brk}  requires amount > 0 and amount <= balance\ndo\n  return balance - amount\nend\n"));
        assert!(matches!(f.contracts.as_slice(), [ContractClause::Requires(..)]), "{brk:?}: {:?}", f.contracts);
        check_err(&format!("function f() returns Int{brk}  return x{brk}end{brk}"), "2:10 unknown identifier `x`");
        let err = parse_module(&format!("function f() returns String\n  return \"a{brk}b\"\nend\n")).expect_err("raw line break in a string");
        assert!(err.message.contains("unterminated string literal"), "{brk:?}: {err}");
    }
}

/// Final audit P1-A2: every position that copies an `Own`-holding place deep-clones the box in
/// `SAL-MIR` (an `if` / `match` value, an array element, a `take` argument it cannot move), so
/// it needs `effects [alloc]`; values that move (a branch's own local, `take` of an owned local)
/// do not.
#[test]
fn final_p1_a2_own_copies_in_branches_arrays_and_take_args_need_alloc() {
    let needle = "deep-clones its `Own` box, which allocates";
    let keep = "function keep(take o: Own<Int>) returns Int\n  return unbox(o)\nend\n";
    let branch = |params: &str, a: &str, b: &str| {
        format!("function main(c: Bool, {params}) returns Int\n  let q = if c\n    {a}\n  else\n    {b}\n  end\n  return unbox(q)\nend\n")
    };
    check_err(&branch("o: Own<Int>", "o", "o"), needle);
    check_err(&branch("take t: Own<Int>", "t", "t"), needle);
    check_err("function main(n: Option<Int>, o: Own<Int>) returns Int\n  let q = match n\n    case Some(v)\n      o\n    case None\n      o\n  end\n  return unbox(q)\nend\n", needle);
    check_err("function main(o: Own<Int>) returns Int\n  let a = [o, o]\n  return 0\nend\n", needle);
    check_err(&format!("{keep}function main(o: Own<Int>) returns Int\n  return keep(take o)\nend\n"), needle);
    let local = branch("take t: Own<Int>", "let x = pass(take t)\n    x", "let y = pass(take t)\n    y");
    check_ok(&format!("function pass(take o: Own<Int>) returns Own<Int>\n  return o\nend\n{local}"));
    check_ok(&format!("{keep}function main(take t: Own<Int>) returns Int\n  return keep(take t)\nend\n"));
    let alloc = branch("o: Own<Int>", "o", "o").replace("returns Int\n  let q", "returns Int effects [alloc]\n  let q");
    check_ok(&alloc);
}

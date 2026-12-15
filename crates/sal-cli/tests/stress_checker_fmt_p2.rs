//! Stress P2 regressions: checker polish (P2-17 a-h, including P2-14's `law` over `Fn`), checker and
//! parser diagnostics (P2-18 a-c) and `sal fmt` `--` comment preservation (P2-07). Each finding has a
//! rejection test for the bad program and an acceptance test for the valid code around it.

use sal_core::lexer::tokenize_with_comments;
use sal_core::parser::pretty_print_module;
use sal_core::{check_module, parse_module};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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

fn check_err(src: &str, needle: &str) -> Vec<String> {
    let found = diags(src);
    assert!(found.iter().any(|d| d.contains(needle)), "expected `{needle}`, got {found:#?}\n{src}");
    found
}

fn parse_err(src: &str) -> String {
    parse_module(src).map(|_| String::new()).unwrap_or_else(|e| e.message)
}

const APPLY_ONCE: &str = "function apply(take f: FnOnce(Int) returns Int, x: Int) returns Int\n  return f(x)\nend\n";
const NOISY: &str = "function(y: Int) returns Int effects [io] do\n    printInt(y)\n    return y\n  end";

#[test]
fn p2_17a_take_fnonce_params_are_effect_polymorphic_and_never_escape() {
    // The callback's effects are charged to the call site, exactly like a borrowed `Fn` parameter.
    check_ok(&format!("{APPLY_ONCE}function main(x: Int) returns Int effects [io]\n  return apply(take {NOISY}, x)\nend\n"));
    let pure = format!("{APPLY_ONCE}function main(x: Int) returns Int\n  return apply(take {NOISY}, x)\nend\n");
    check_err(&pure, "higher-order effect violation: `main` (effects none) passes a callback with effects [io]");
    // Forwarding to another polymorphic `FnOnce` parameter is a call, not an escape.
    let twice = "function twice(take g: FnOnce(Int) returns Int, x: Int) returns Int\n  return apply(take g, x)\nend\n";
    check_ok(&format!("{APPLY_ONCE}{twice}function main(x: Int) returns Int effects [io]\n  return twice(take {NOISY}, x)\nend\n"));
    // Keeping it (return, store, generic `take`) would launder its effects: it stays non-escaping.
    check_err("function keep(take f: FnOnce(Int) returns Int) returns FnOnce(Int) returns Int\n  return f\nend\n", "escaping closure `f` is returned");
    let generic = "function hold<a>(take v: a) returns a\n  return v\nend\nfunction keep(take f: FnOnce(Int) returns Int) returns Int\n  let g = hold(take f)\n  return g(1)\nend\n";
    check_err(generic, "escaping closure `f`");
    // A borrowed `FnOnce` still cannot be called, and a reusable `take` `Fn` is not polymorphic.
    check_err("function apply(f: FnOnce(Int) returns Int) returns Int\n  return f(1)\nend\n", "through a borrowed binding");
    let reusable = format!("function run(take f: Fn(Int) returns Int) returns Int\n  return f(1)\nend\nfunction main() returns Int effects [io]\n  return run(take {NOISY})\nend\n");
    check_err(&reusable, "expects `Fn(Int) returns Int`");
}

const ACCT: &str = "record Acct\n  id: Int\n  key: Secret<Int>\nend\n";

#[test]
fn p2_17b_closure_taint_is_field_sensitive() {
    // Public fields of a record that also carries a secret are not secret.
    check_ok(&format!("{ACCT}function main(a: Acct) returns Int\n  let f = function(x: Int) returns Int do\n    return x + a.id\n  end\n  return f(1)\nend\n"));
    check_ok(&format!("{ACCT}function main(a: Acct) returns Int effects [io]\n  let f = function(x: Int) returns Int effects [io] do\n    printInt(a.id)\n    return x\n  end\n  return f(1)\nend\n"));
    check_ok(&format!("{ACCT}function twice(x: Int) returns Int\n  return x * 2\nend\nfunction main(a: Acct, s: Secret<Int>) returns Int\n  let f = function(x: Int) returns Int do\n    return twice(a.id) + twice(x)\n  end\n  return f(1)\nend\n"));
    // A secret field, or the whole secret-carrying record handed to a helper, stays tainted.
    let whole = format!("{ACCT}function idOf(a: Acct) returns Int\n  return a.id\nend\nfunction main(a: Acct) returns Int\n  let f = function(x: Int) returns Int do\n    return idOf(a) + x\n  end\n  return f(1)\nend\n");
    check_err(&whole, "closure exposes secret `a`");
    let sink = format!("{ACCT}function main(a: Acct) returns Int effects [io]\n  let f = function(x: Int) returns Int effects [io] do\n    let k = a.key\n    printSecret(k)\n    return x\n  end\n  return f(1)\nend\nfunction printSecret(k: Secret<Int>) returns Unit effects [io]\n  return\nend\n");
    let found = diags(&sink);
    assert!(found.iter().any(|d| d.contains("secret")), "a secret field reaching an `io` sink must be reported: {found:#?}");
}

const NEST: &str = "must record Token\n  v: Int\nend\nfunction consume(take t: Token) returns Int\n  let Token(v) = take t\n  return v\nend\nmust record Inner\n  t: Token\n  w: Int\nend\nmust record Outer\n  inner: Inner\n  n: Int\nend\n";

#[test]
fn p2_17c_nested_must_patterns_consume_inner_records() {
    check_ok(&format!("{NEST}function main(take o: Outer) returns Int\n  let Outer(inner: Inner(t, w: weight), n) = take o\n  return consume(take t) + n + weight\nend\n"));
    // The nested linear field is still tracked: dropping it is an error.
    check_err(&format!("{NEST}function main(take o: Outer) returns Int\n  let Outer(inner: Inner(t, w), n) = take o\n  return n + w\nend\n"), "linear `must` value `t: Token`");
    check_err(&format!("{NEST}function main(take o: Outer) returns Int\n  let Outer(inner: Inner(t), n) = take o\n  return consume(take t) + n\nend\n"), "missing field `w` in record pattern");
    // A field path cannot be moved out on its own (it would leave a half-moved record).
    let path = parse_err(&format!("{NEST}function main(take o: Outer) returns Int\n  let Inner(t, w) = take o.inner\n  return consume(take t) + w\nend\n"));
    assert!(path.contains("cannot `take` a field path of `o`") && path.contains("let Outer(inner: Inner(..), ..) = take o"), "{path}");
    // The pattern prints back as written, with no private `$take` names, and re-parses identically.
    let src = format!("{NEST}function main(take o: Outer) returns Int\n  let Outer(inner: Inner(t: tok, w: _), n) = take o\n  return consume(take tok) + n\nend\n");
    let module = parse_module(&src).expect("parse");
    let printed = pretty_print_module(&module);
    assert!(printed.contains("let Outer(inner: Inner(t: tok, w: _), n) = take o") && !printed.contains('$'), "{printed}");
    assert_eq!(parse_module(&printed).map(|m| pretty_print_module(&m)).as_deref(), Ok(printed.as_str()));
}

#[test]
fn p2_17d_some_none_branches_infer_option_without_cascades() {
    let tail = "  match x\n    case Some(y)\n      return y\n    case None\n      return 0\n  end\nend\n";
    check_ok(&format!("function main(c: Bool, v: Int) returns Int\n  let x = if c\n    Some(v)\n  else\n    None\n  end\n{tail}"));
    check_ok(&format!("function main(c: Bool, v: Int) returns Int\n  let x = if c\n    None\n  else\n    Some(v)\n  end\n{tail}"));
    check_ok(&format!("function main(k: Int, v: Int) returns Int\n  let x = match k\n    case 0\n      None\n    else\n      Some(v)\n  end\n{tail}"));
    // With no typed branch there is still nothing to infer from: one diagnostic, as before.
    let found = check_err("function main(c: Bool) returns Int\n  let x = if c\n    None\n  else\n    None\n  end\n  return 0\nend\n", "cannot infer type argument for `None`");
    assert_eq!(found.len(), 1, "{found:#?}");
    let then = parse_err("function main(c: Bool, v: Int) returns Option<Int>\n  return if c then Some(v) else None\nend\n");
    assert!(then.contains("SAL `if` has no `then`"), "{then}");
}

#[test]
fn p2_17e_copying_an_own_box_requires_alloc() {
    let needle = "deep-clones its `Own` box, which allocates";
    check_err("function main(o: Own<Int>) returns Int\n  let p = o\n  return 0\nend\n", needle);
    check_err("record B\n  o: Own<Int>\nend\nfunction main(b: B) returns Int\n  let c = B(o: b.o)\n  return 0\nend\n", needle);
    check_err("function main(o: Own<Int>) returns Int\n  let s = Some(o)\n  return 0\nend\n", needle);
    check_err("record B\n  o: Own<Int>\nend\nfunction main(b: B) returns Own<Int>\n  return b.o\nend\n", needle);
    check_err("function main(o: Own<Int>, edit p: Own<Int>) returns Int\n  p = o\n  return 0\nend\n", needle);
    // With `alloc`, or when the box only moves (`take`, a returned local, destructuring), it is fine.
    check_ok("function main(o: Own<Int>) returns Int effects [alloc]\n  let p = o\n  return 0\nend\n");
    check_ok("function main(take o: Own<Int>) returns Own<Int>\n  return o\nend\n");
    check_ok("function main(take o: Own<Int>) returns Option<Own<Int>>\n  return Some(take o)\nend\n");
    check_ok("must record B\n  o: Own<Int>\nend\nfunction main(take b: B) returns Own<Int>\n  let B(o) = take b\n  return o\nend\n");
    check_ok("function main(o: Own<Int>) returns Int\n  return unbox(o)\nend\n");
}

#[test]
fn p2_17f_oversized_arrays_of_child_handles_are_rejected_by_check() {
    let holder = |n: usize| format!("record Holder\n  xs: Array<List<Int>, {n}>\nend\nfunction main(h: List<Holder>) returns Int effects [alloc]\n  return listLength(h)\nend\n");
    check_err(&holder(300), "it keeps container handles in an `Array` of 300 elements, more than the 256");
    check_err("record R\n  q: Queue<Int>\nend\nfunction main(m: Map<Int, Array<R, 257>>) returns Int\n  return 0\nend\n", "`Array` of 257 elements");
    check_ok(&holder(256));
    check_ok("function main(h: List<Array<Int, 4096>>) returns Int effects [alloc]\n  return listLength(h)\nend\n");
}

#[test]
fn p2_17g_ffi_result_status_must_hold_an_int32() {
    for narrow in ["Int8", "UInt8", "Int16", "UInt16", "UInt32", "UInt64"] {
        let src = format!("extern function cRead(fd: Int32) returns Result<Int32, {narrow}> effects [ffi]\n");
        check_err(&src, &format!("`Result` error type `{narrow}` of extern function `cRead` cannot hold its C `int32_t` status"));
    }
    for wide in ["Int32", "Int64", "Int"] {
        check_ok(&format!("extern function cRead(fd: Int32) returns Result<Int32, {wide}> effects [ffi]\n"));
    }
}

#[test]
fn p2_17h_laws_over_function_values_are_rejected_by_check() {
    let needle = "holds a function value, which `sal test` cannot generate";
    check_err("law applyId(f: Fn(Int) returns Int, x: Int)\n  ensures f(x) == f(x)\n  proof tested\nend\n", needle);
    check_err("record Cb\n  run: Fn(Int) returns Int\nend\nlaw viaRecord(c: Cb, x: Int)\n  ensures x == x\n  proof tested\nend\n", needle);
    check_ok("function double(x: Int) returns Int\n  return x * 2\nend\nlaw doubleIsEven(x: Int)\n  ensures double(x) % 2 == 0\n  proof tested\nend\n");
}

#[test]
fn p2_18a_min_max_order_values_of_one_integer_unit() {
    let units = "unit Millis: Int\nunit Ticks: UInt8\nunit Meters: Float\n";
    check_ok(&format!("{units}function f(a: Millis, b: Millis) returns Millis\n  return min(a, b)\nend\nfunction g(a: Ticks, b: Ticks) returns Ticks\n  return max(a, b)\nend\n"));
    check_err(&format!("{units}function f(a: Millis, b: Ticks) returns Millis\n  return min(a, b)\nend\n"), "`min` requires identical integer types, got `Millis` and `Ticks`");
    let found = check_err(&format!("{units}function f(a: Meters, b: Meters) returns Meters\n  return max(a, b)\nend\n"), "`max` requires an integer type or a `unit` over one, got `Meters`");
    assert!(!found.iter().any(|d| d.contains("`Meters` and `Meters`")), "{found:#?}");
}

#[test]
fn p2_18b_duplicate_and_unreachable_match_arms_are_reported() {
    let choice = "choice C\n  A\n  B\nend\n";
    check_err("function f(k: Int) returns Int\n  match k\n    case 1\n      return 1\n    case 1\n      return 2\n    else\n      return 0\n  end\nend\n", "duplicate `match` arm `case 1`");
    check_err(&format!("{choice}function f(c: C) returns Int\n  match c\n    case A\n      return 1\n    case A\n      return 3\n    case B\n      return 2\n  end\nend\n"), "duplicate `match` arm `case A`");
    check_err(&format!("{choice}function f(c: C) returns Int\n  match c\n    case A\n      return 1\n    else\n      return 0\n    case B\n      return 2\n  end\nend\n"), "unreachable `match` arm: it follows the wildcard `else` arm");
    check_err("function f(b: Bool) returns Int\n  return match b\n    case true\n      1\n    case true\n      2\n    else\n      3\n  end\nend\n", "duplicate `match` arm `case true`");
    check_ok(&format!("{choice}function f(c: C, k: Int) returns Int\n  match c\n    case A\n      return 1\n    case B\n      return match k\n        case 1\n          1\n        case 2\n          2\n        else\n          0\n      end\n  end\nend\n"));
}

#[test]
fn p2_18c_parse_errors_name_sal_tokens_and_hide_private_names() {
    for (src, want) in [
        ("function main(x: Int) returns Int\n  let old = 3\n  return x\nend\n", "expected variable name, found keyword `old`"),
        ("function true() returns Int\n  return 1\nend\n", "expected function name, found keyword `true`"),
        ("function f(x: Int) returns Int\n  return x\n", "expected `end`, found end of file"),
        ("function f(x: Int) returns Int\n  return (x\nend\n", "found keyword `end`"),
    ] {
        let message = parse_err(src);
        assert!(message.contains(want), "want `{want}` in `{message}`");
        for internal in ["`Old`", "`True`", "`Eof`", "`End`", "Ident("] {
            assert!(!message.contains(internal), "internal token name {internal} leaked: {message}");
        }
    }
    let rec = "record P\n  a: Int\n  b: Int\nend\n";
    for body in ["  let P(a, b) = take q\n", "  let P(a, b) = take x\n"] {
        let found = diags(&format!("{rec}function main(x: Int) returns Int\n{body}  return a + b\nend\n"));
        assert_eq!(found.len(), 1, "one root-cause diagnostic, no cascade: {found:#?}");
        assert!(!found.iter().any(|d| d.contains('$')), "private destructuring name leaked: {found:#?}");
    }
}

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temp_dir() -> TempDir {
    let n = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("sal_stress_p2_fmt_{}_{n}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp dir");
    TempDir(dir)
}

fn fmt_stdout(path: &Path) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(["fmt", "--stdout"]).arg(path).output().expect("run sal fmt");
    assert!(out.status.success(), "sal fmt --stdout {}: {}", path.display(), String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).expect("utf-8")
}

fn comments(src: &str) -> Vec<String> {
    tokenize_with_comments(src).expect("lex").1.into_iter().map(|c| c.text.trim_end().to_owned()).collect()
}

/// `sal fmt` output keeps the program (same canonical AST), every comment in order, and is a fixed point.
fn assert_fmt_preserves(name: &str, src: &str) -> String {
    let dir = temp_dir();
    let file = dir.0.join(name);
    fs::write(&file, src).expect("write");
    let once = fmt_stdout(&file);
    let canon = |s: &str| parse_module(s).map(|m| pretty_print_module(&m)).unwrap_or_else(|e| panic!("{name}: {e}\n{s}"));
    assert_eq!(canon(&once), canon(src), "{name}: formatting changed the program");
    assert_eq!(comments(&once), comments(src), "{name}: comments lost, duplicated or reordered:\n{once}");
    fs::write(&file, &once).expect("write");
    assert_eq!(fmt_stdout(&file), once, "{name}: fmt(fmt(x)) != fmt(x)");
    let check = Command::new(env!("CARGO_BIN_EXE_sal")).args(["fmt", "--check"]).arg(&file).output().expect("run sal fmt --check");
    assert!(check.status.success(), "{name}: --check after fmt: {}", String::from_utf8_lossy(&check.stdout));
    once
}

#[test]
fn p2_07_fmt_keeps_comments_of_the_shipped_examples() {
    let examples = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
    for name in ["bank.sal", "plc_interlock.sal"] {
        let src = fs::read_to_string(examples.join(name)).expect("read example");
        assert!(!comments(&src).is_empty(), "{name} has comments");
        let out = assert_fmt_preserves(name, &src);
        assert!(out.starts_with("-- SAL Example"), "{name}: header comment moved:\n{out}");
    }
}

#[test]
fn p2_07_fmt_places_comments_deterministically() {
    let src = "-- header\n\nrecord P -- the point\n  x: Int -- abscissa\n  -- y next\n  y: Int\nend\n\
function pick(b: Bool, p: P) returns Int\n    -- leading\n  if b -- branch\n    return p.x -- x\n  else\n    -- else body\n    return p.y\n  end\n\
  -- trailing note before end\nend\n\nfunction s() returns String\n  return \"a -- not a comment\" -- but this is\nend\n-- footer\n";
    let out = assert_fmt_preserves("tricky.sal", src);
    for line in ["record P -- the point", "  x: Int -- abscissa", "  -- y next\n  y: Int", "  if b -- branch", "    return p.x -- x",
        "  else\n    -- else body\n    return p.y", "  -- trailing note before end\nend", "\"a -- not a comment\" -- but this is", "-- footer\n"] {
        assert!(out.contains(line), "`{line}` not in:\n{out}");
    }
    assert!(out.starts_with("-- header\n\nrecord P"), "{out}");
    // Comments around joined lines and CRLF input keep their order.
    assert_fmt_preserves("joined.sal", "function add(a: Int, b: Int) returns Int\n  return a + b\nend\nfunction f(a: Int) returns Int\n  return add( -- first\n    a, -- second\n    -- own line\n    a) -- last\nend\n");
    assert_fmt_preserves("crlf.sal", "-- one\r\nfunction f() returns Int -- two\r\n  return 1\r\nend\r\n-- three\r\n");
    assert_fmt_preserves("only.sal", "-- nothing but a comment\n");
}

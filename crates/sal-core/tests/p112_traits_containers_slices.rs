//! Phase 1.1.2: structural `Eq` / `Ord` / `Hash`, typed deterministic containers with
//! legacy `Int`-handle compatibility, non-escaping `Slice<T>` / `StrSlice`, and the
//! `Option` / `Result` helpers.

use sal_core::{TargetId, TargetIncompatibilityReason as Why, analyze_module_targets, check_module, parse_module};

fn errors(src: &str) -> Vec<String> {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    match check_module(&module) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| d.message).collect(),
    }
}

fn ok(src: &str) {
    let errs = errors(src);
    assert!(errs.is_empty(), "unexpected errors {errs:#?}\n{src}");
}

fn rejects(src: &str, needle: &str) {
    let errs = errors(src);
    assert!(errs.iter().any(|e| e.contains(needle)), "expected `{needle}` in {errs:#?}\n{src}");
}

const DECLS: &str = "record Point\n  x: Int\n  y: Int\nend\nchoice Shape\n  Dot\n  Circle(r: Int)\nend\nunit Cents: Int\nrecord Reading\n  v: Float\nend\nmust record Token\n  id: Int\nend\n";

fn body(ret: &str, lines: &str) -> String {
    format!("{DECLS}function f(p: Point, q: Point, s: Shape, t: Shape) returns {ret}\n{lines}end\n")
}

#[test]
fn structural_eq_ord_hash_on_concrete_types() {
    ok(&body("Bool", "  return p == q and p < q and s <= t and (100 Cents) > (5 Cents)\n"));
    ok(&body("UInt64", "  let o: Option<Int> = Some(1)\n  let r: Result<Int, String> = Ok(2)\n  let a = [p, q]\n  return hash(p) ^ hash(s) ^ hash(o) ^ hash(r) ^ hash(a) ^ hash(\"txt\") ^ hash(true)\n"));
    ok(&body("Bool", "  let a: Option<Int> = None\n  let b: Option<Int> = Some(3)\n  let x: Float = 1.5\n  return a < b and x < 2.0 and \"ab\" < \"b\"\n"));
    ok(&body("Bool", "  let r = Reading(v: 1.0)\n  return r == Reading(v: 1.0)\n"));
    rejects(&body("Bool", "  let r = Reading(v: 1.0)\n  return r < Reading(v: 2.0)\n"), "no total order");
    rejects(&body("UInt64", "  let x: Float = 1.0\n  return hash(x)\n"), "not hashable");
    rejects(&body("UInt64", "  return hash(Reading(v: 1.0))\n"), "not hashable");
    rejects(&body("Bool", "  let a: Secret<Int> = 1\n  let b: Secret<Int> = 2\n  return a < b\n"), "secret");
    rejects(&body("UInt64", "  let a: Secret<Int> = 1\n  return hash(a)\n"), "secret");
    rejects(&format!("{DECLS}function f(take a: Token, take b: Token) returns Bool\n  return a < b\nend\n"), "linear `must`");
    rejects(&body("Bool", "  let xs: List<Int> = listNew()\n  return xs == xs\n"), "no structural");
}

#[test]
fn legacy_int_handle_containers_keep_checking() {
    ok("function f() returns Int effects [alloc]\n  let xs = listNew()\n  listPush(xs, 1)\n  let m = mapNew()\n  mapSet(m, 1, 2)\n  let s = setNew()\n  setInsert(s, 3)\n  let q = queueNew()\n  queuePush(q, 4)\n  let p = poolNew()\n  let id = poolAlloc(p, 5)\n  let removed: Bool = mapRemove(m, 1)\n  return listGet(xs, 0) + mapKeyAt(m, 0) + setGetAt(s, 0) + queuePop(q) + poolGet(p, id) + setLength(s)\nend\n");
    rejects("function f() returns Int\n  let s = setNew()\n  return 0\nend\n", "effect violation");
}

#[test]
fn typed_containers_check_elements_keys_and_ids() {
    ok("record Node\n  v: Int\nend\nfunction f() returns Int32 effects [alloc]\n  let xs: List<Int32> = listNew()\n  listPush(xs, 5)\n  let names = listNew<String>()\n  listPush(names, \"a\")\n  let m = mapNew<String, Int32>()\n  mapSet(m, \"k\", 7)\n  let key: String = mapKeyAt(m, 0)\n  let s: Set<Int> = setNew()\n  setInsert(s, 1)\n  let q = queueNew<Bool>()\n  queuePush(q, true)\n  let flag: Bool = queuePop(q)\n  let p = poolNew<Node>()\n  let id: Id<Node> = poolAlloc(p, Node(v: 3))\n  let n: Node = poolGet(p, id)\n  let x: Int32 = listGet(xs, 0)\n  return x + mapGet(m, key) + stringLength(listGet(names, 0)) as Int32\nend\n");
    rejects("function f() returns Int effects [alloc]\n  let xs: List<Int32> = listNew()\n  listPush(xs, \"s\")\n  return 0\nend\n", "expects `Int32`, got `String`");
    rejects("must record T\n  v: Int\nend\nfunction f() returns Int effects [alloc]\n  let xs: List<T> = listNew()\n  return 0\nend\n", "cannot hold linear `must`");
    rejects("function f() returns Int effects [alloc]\n  let m: Map<Float, Int> = mapNew()\n  return 0\nend\n", "must be hashable");
    rejects("function f() returns Int effects [alloc]\n  let s = setNew<Secret<Int>>()\n  return 0\nend\n", "must be hashable");
    ok("function f() returns Int effects [alloc]\n  let s: List<Secret<Int>> = listNew()\n  return listLength(s)\nend\n");
    rejects("function f(xs: List<Secret<Int>>) returns Int effects [io]\n  return printInt(listGet(xs, 0))\nend\n", "expects `Int`, got `Secret<Int>`");
    rejects("function f() returns Int effects [alloc]\n  let xs = listNew<Int, Int>()\n  return 0\nend\n", "invalid container type");
}

#[test]
fn slices_never_escape() {
    let prefix = "function touch(edit s: Slice<Int>) returns Int\n sliceSet(edit s, 0, 1)\n return 1\nend\nfunction f(edit s: Slice<Int>) returns Int\n";
    ok(&format!("{prefix} return touch(subSliceEdit(edit s, 1, sliceLength(s)))\nend"));
    for bounds in ["touch(edit s), 2", "1, touch(edit s)"] {
        rejects(&format!("{prefix} return touch(subSliceEdit(edit s, {bounds}))\nend"), "aliasing");
    }
    ok("function bump(edit s: Slice<Int>) returns Unit\n sliceSet(edit s, 0, sliceGet(s, 0) + 1)\nend\nfunction f() returns Int\n var a = [1, 2]\n bump(subSliceEdit(asEditSlice(edit a), 0, 1))\n return arrayGet(a, 0)\nend\n");
    rejects("function f() returns Int\n var a = [1, 2]\n var s = asSlice(a)\n sliceSet(edit s, 0, 3)\n return 0\nend\n", "only an edit Slice");
    rejects("function f(edit s: Slice<Int>) returns Int\n let t = s\n sliceSet(edit s, 0, 3)\n return sliceGet(t, 0)\nend\n", "borrows it");
    ok("function sum(s: Slice<Int>) returns Int\n  var total = 0\n  for i in 0..sliceLength(s)\n    total = total + sliceGet(s, i)\n  end\n  return total\nend\nfunction f() returns Int\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  let t = subSlice(s, 1, 3)\n  let idx: Int32 = 0\n  return sum(t) + sliceGet(s, idx)\nend\n");
    ok("function f(text: String) returns Int effects [alloc]\n  let a = asStrSlice(text)\n  let b = strSubSlice(a, 0, 2)\n  let same = strSliceEquals(a, b) or a == b\n  return strSliceLength(b) + strSliceByteAt(a, 0)\nend\n");
    rejects("function f(s: Slice<Int>) returns Slice<Int>\n  return s\nend\n", "cannot return borrowed view");
    rejects("function f(s: StrSlice) returns Option<StrSlice>\n  return None\nend\n", "nested inside another type");
    rejects("record R\n  s: Slice<Int>\nend\n", "cannot hold a borrowed");
    rejects("choice C\n  A(s: StrSlice)\nend\n", "cannot hold a borrowed");
    rejects("function f(take s: Slice<Int>) returns Int\n  return 0\nend\n", "only be a `read` parameter");
    rejects("function f() returns Int effects [alloc]\n  let xs: List<StrSlice> = listNew()\n  return 0\nend\n", "nested inside another type");
    rejects("function id(x: a) returns a\n  return x\nend\nfunction f(s: Slice<Int>) returns Int\n  let t = id(s)\n  return 0\nend\n", "cannot be instantiated with borrowed view");
}

#[test]
fn slices_block_mutation_and_moves_of_their_backing_storage() {
    rejects("function f() returns Int\n  var arr = [1, 2, 3]\n  let s = asSlice(arr)\n  arraySet(edit arr, 0, 9)\n  return sliceGet(s, 0)\nend\n", "while slice `s` borrows it");
    rejects("function f() returns Int\n  var arr = [1, 2, 3]\n  let s = asSlice(arr)\n  let t = subSlice(s, 0, 1)\n  arr = [4, 5, 6]\n  return sliceGet(t, 0)\nend\n", "while slice");
    rejects("function f() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  let s = asSlice(xs)\n  listPush(xs, 1)\n  return sliceLength(s)\nend\n", "while slice `s` borrows it");
    rejects("function g(edit a: Array<Int, 2>) returns Int\n  return 0\nend\nfunction f() returns Int\n  var arr = [1, 2]\n  let s = asSlice(arr)\n  return g(edit arr)\nend\n", "while slice `s` borrows it");
    ok("function f() returns Int\n  var arr = [1, 2, 3]\n  if true\n    let s = asSlice(arr)\n    let x = sliceGet(s, 0)\n  end\n  arraySet(edit arr, 0, 9)\n  return arrayGet(arr, 0)\nend\n");
    ok("function f() returns Int\n  var i = 0\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  let t = subSlice(s, i, 2)\n  i = i + 1\n  return sliceGet(t, 0) + i\nend\n");
}

const OPTION_SRC: &str = "choice ParseError\n  Empty\n  Bad(code: Int)\nend\nchoice AppError\n  Config(code: Int)\nend\nfunction parse(x: Int) returns Result<Int, ParseError>\n  if x < 0\n    return Err(Bad(code: x))\n  end\n  return Ok(x)\nend\nfunction load(x: Int, o: Option<Int>) returns Result<Int, AppError>\n  let v = try withContext(parse(x), Config(code: 7))\n  let w = try okOr(o, Config(code: 1))\n  let n: Option<Int> = None\n  let both = isSome(o) and isNone(n) and isOk(parse(1)) and isErr(parse(-1))\n  return Ok(v + w + unwrapOr(o, 0) + unwrapOr(parse(x), 5))\nend\n";

#[test]
fn option_result_helpers_and_typed_error_context() {
    ok(OPTION_SRC);
    rejects("must record M\n  v: Int\nend\nchoice E\n  X\nend\nfunction f(take m: M, o: Option<Int>) returns Result<Int, M>\n  return okOr(o, take m)\nend\n", "silently drop");
    rejects("function f(r: Result<Int, String>) returns Int\n  return unwrapOr(r, true)\nend\n", "expects `Int`, got `Bool`");
}

#[test]
fn p112_types_and_builtins_get_capability_tiers() {
    let module = parse_module("record Node\n  v: Int32\n  next: Option<Own<Node>>\nend\nfunction view(s: Slice<Int32>) returns Int32\n  return sliceGet(s, 0)\nend\nfunction text(t: StrSlice) returns Int\n  return strSliceLength(t)\nend\nfunction mk(x: Int32) returns Own<Int32> effects [alloc]\n  return own(x)\nend\nfunction sets() returns Int effects [alloc]\n  let s = setNew()\n  return setLength(s)\nend\n").expect("parse");
    let report = analyze_module_targets(&module);
    let tier = |name: &str| report.functions.get(name).map(|r| r.facts.capability_tier);
    // `StrSlice` is a zero-copy view like `Slice<T>`; only `text`'s `Int` result costs.
    assert_eq!(tier("text"), Some(sal_core::CapabilityTier::Core64));
    assert_eq!(tier("mk"), Some(sal_core::CapabilityTier::Alloc));
    assert_eq!(tier("sets"), Some(sal_core::CapabilityTier::Alloc));
    assert_eq!(tier("view"), Some(sal_core::CapabilityTier::Core32));
    for name in ["view", "text", "mk", "sets"] {
        let sym = report.functions.get(name).expect("symbol");
        assert!(sym.is_compatible(TargetId::Native), "{name}: {:?}", sym.reasons(TargetId::Native));
    }
    let node = report.types.get("Node").expect("Node");
    assert_eq!(node.facts.capability_tier, sal_core::CapabilityTier::Alloc);
}

/// Native, WASM, C11, Rust, Swift, Kotlin and JS: every target outside the WGSL / ST subsets.
const HOSTED: [TargetId; 7] =
    [TargetId::Native, TargetId::Wasm, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js];

/// Compatible targets of each function in `src`, which must check.
fn compat(src: &str) -> std::collections::BTreeMap<String, Vec<TargetId>> {
    ok(src);
    let report = analyze_module_targets(&parse_module(src).expect("parse"));
    report.functions.into_iter().map(|(name, sym)| (name, sym.facts.compatible_targets)).collect()
}

#[test]
fn monomorphized_p112_features_compile_on_every_hosted_target() {
    let options = compat(OPTION_SRC);
    assert_eq!(options["parse"], HOSTED);
    assert_eq!(options["load"], HOSTED);
    let ordered = compat(&body("Bool", "  return p == q and p < q and s <= t and (100 Cents) > (5 Cents)\n"));
    assert_eq!(ordered["f"], HOSTED);
    let slices = compat("function sum(s: Slice<Int>) returns Int\n  var total = 0\n  for i in 0..sliceLength(s)\n    total = total + sliceGet(s, i)\n  end\n  return total\nend\nfunction f() returns Int\n  let arr = [1, 2, 3]\n  let s = asSlice(arr)\n  return sum(subSlice(s, 1, 3))\nend\n");
    assert_eq!((&slices["sum"], &slices["f"]), (&HOSTED.to_vec(), &HOSTED.to_vec()));
    // Hashing text walks `stringLength` / `stringByteAt` (C11 lowers both) and `String`
    // needs a heap WASM 1.0 builds do not link.
    let hashed = compat(&body("UInt64", "  let o: Option<Int> = Some(1)\n  let r: Result<Int, String> = Ok(2)\n  return hash(p) ^ hash(s) ^ hash(o) ^ hash(r) ^ hash(\"txt\")\n"));
    assert_eq!(hashed["f"], [TargetId::Native, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js]);
    let scalar_hash = compat(&body("UInt64", "  let a = [p, q]\n  return hash(p) ^ hash(s) ^ hash(a) ^ hash(true)\n"));
    assert_eq!(scalar_hash["f"], HOSTED);
}

const P112: &str = "\
record P\n  x: Int32\n  y: Int32\nend\n\
choice Shape\n  Dot\n  Circle(r: Int32)\nend\n\
record Box<a>\n  value: a\nend\n\
function id(x: a) returns a\n  return x\nend\n\
function unbox32(b: Box<Int32>) returns Int32\n  return id(b.value)\nend\n\
function same(p: P, q: P) returns Bool\n  return p == q and p <= q and [p, q] != [q, p]\nend\n\
function shapes(s: Shape, t: Shape) returns Bool\n  return s == t or s < t\nend\n\
function hashP(p: P) returns UInt64\n  return hash(p)\nend\n\
function opt(o: Option<Int32>) returns Int32\n  if isSome(o)\n    return unwrapOr(o, 0)\n  end\n  return 1\nend\n\
function tryIt(r: Result<Int32, Int32>) returns Result<Int32, Int32>\n  let v = try r\n  return Ok(v + 1)\nend\n\
function view(s: Slice<Int32>) returns Int32\n  return sliceGet(s, 0)\nend\n\
function recView(s: Slice<P>) returns Int32\n  let e = sliceGet(s, 0)\n  return e.x\nend\n\
function text(t: StrSlice) returns Int32\n  return 0\nend\n\
function boxed(x: Int32) returns Own<Int32> effects [alloc]\n  return own(x)\nend\n\
function names(a: String, b: String) returns Bool\n  return a == b\nend\n\
function order(a: String, b: String) returns Bool\n  return a < b\nend\n";

#[test]
fn phase_112_features_match_the_monomorphizing_backends() {
    ok(P112);
    let report = analyze_module_targets(&parse_module(P112).expect("parse"));
    let sym = |name: &str| report.functions.get(name).unwrap_or_else(|| panic!("{name}"));
    let targets = |name: &str| sym(name).facts.compatible_targets.clone();
    // Generic functions and records, and structural record / array `==` / `<`: all 9 targets.
    for name in ["id", "unbox32", "same"] {
        assert_eq!(targets(name), TargetId::ALL.to_vec(), "{name}: {}", sym(name));
    }
    assert!(report.types.get("Box").expect("Box").facts.compatible_targets.len() == TargetId::ALL.len());
    // Payload choices, `Option` / `Result` helpers, `try`, `hash` and `Slice<T>`: every
    // target except the WGSL / ST device subsets.
    for name in ["shapes", "hashP", "opt", "tryIt", "view"] {
        assert_eq!(targets(name), HOSTED.to_vec(), "{name}: {}", sym(name));
    }
    assert_eq!(sym("hashP").reasons(TargetId::St), [Why::UsesBuiltin("hash".to_string())]);
    assert_eq!(
        sym("hashP").reasons(TargetId::Wgsl),
        [Why::Uses64BitScalar("UInt64".to_string()), Why::UsesBuiltin("hash".to_string())]
    );
    let generic = |ty: &str| Why::UsesGenericType(ty.to_string());
    let builtin = |b: &str| Why::UsesBuiltin(b.to_string());
    assert_eq!(sym("opt").reasons(TargetId::St), [generic("Option"), builtin("isSome"), builtin("unwrapOr")]);
    assert_eq!(sym("tryIt").reasons(TargetId::St), [generic("Result")]);
    assert_eq!(sym("view").reasons(TargetId::St), [generic("Slice"), builtin("sliceGet")]);
    assert_eq!(sym("view").facts.capability_tier, sal_core::CapabilityTier::Core32);
    // C11 views only scalar elements; WASM lays aggregate views out in linear memory.
    let rec_view = targets("recView");
    assert_eq!(rec_view, [TargetId::Native, TargetId::Wasm, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js]);
    assert_eq!(sym("recView").reasons(TargetId::C11), [generic("Slice")]);
    // `StrSlice` views and `Own` boxes need the heap runtime only Native links.
    for name in ["text", "boxed"] {
        assert_eq!(targets(name), [TargetId::Native], "{name}: {}", sym(name));
    }
    // Text comparisons lower to `stringEquals` / `stringLength` / `stringByteAt`, which every
    // `String` target (C11 included) lowers; WASM 1.0 links no `String` heap.
    let hosted_text = [TargetId::Native, TargetId::C11, TargetId::Rust, TargetId::Swift, TargetId::Kotlin, TargetId::Js];
    assert_eq!(targets("names"), hosted_text);
    assert!(sym("names").reasons(TargetId::Wgsl).contains(&builtin("stringEquals")));
    assert_eq!(targets("order"), hosted_text);
    assert!(sym("order").reasons(TargetId::St).contains(&builtin("stringByteAt")));
}

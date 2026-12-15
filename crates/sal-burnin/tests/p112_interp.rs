//! Reference-interpreter semantics for the Phase 1.1.2 frontend: generics, `Own<T>`,
//! `Option` / `Result` helpers, structural `Eq` / `Ord` / `Hash`, deterministic typed
//! containers, and `Slice<T>` / `StrSlice` views.

use sal_burnin::sal_interp::{EvalOutcome, EvalValue, SalFault, eval_sal_source};
use sal_codegen::runtime::{sal_rt_hash_init, sal_rt_hash_mix};

fn run(src: &str, fuel: u64) -> EvalOutcome {
    eval_sal_source(src, "entry", fuel).unwrap_or_else(|e| panic!("{e}\n{src}"))
}

fn value(src: &str) -> EvalValue {
    match run(src, 1_000_000) {
        EvalOutcome::Value(v) => v,
        EvalOutcome::Fault(f) => panic!("unexpected fault {f:?}\n{src}"),
    }
}

fn fault(src: &str) -> SalFault {
    match run(src, 1_000_000) {
        EvalOutcome::Fault(f) => f,
        EvalOutcome::Value(v) => panic!("expected fault, got {v:?}\n{src}"),
    }
}

fn entry(ret: &str, body: &str) -> String {
    format!("function entry() returns {ret} effects [alloc]\n{body}end\n")
}

/// The runtime's structural hash of a word stream.
fn runtime_hash(words: &[i64]) -> u64 {
    words.iter().fold(sal_rt_hash_init(), |acc, w| sal_rt_hash_mix(acc, *w)).cast_unsigned()
}

#[test]
fn generic_records_and_functions_instantiate_literal_types() {
    let decls = "record Box<a>\n  v: a\nend\nchoice Tree<a>\n  Leaf(v: a)\n  Empty\nend\nfunction pick(x: a, y: a) returns a\n  return y\nend\nfunction wrap<a>(x: a) returns Box<a>\n  return Box(v: x)\nend\n";
    let src = |ret: &str, body: &str| format!("{decls}{}", entry(ret, body));
    assert_eq!(value(&src("Int32", "  let b: Box<Int32> = Box(v: 5)\n  return b.v\n")), EvalValue::Int32(5));
    assert_eq!(value(&src("Int32", "  let b = Box<Int32>(v: 6)\n  return b.v\n")), EvalValue::Int32(6));
    assert_eq!(value(&src("UInt8", "  let x: UInt8 = 1\n  return pick(x, 200)\n")), EvalValue::UInt8(200));
    assert_eq!(value(&src("Int16", "  return pick<Int16>(1, 2)\n")), EvalValue::Int16(2));
    assert_eq!(value(&src("Int32", "  let t: Tree<Int32> = Leaf(v: 9)\n  match t\n    case Leaf(v)\n      return v\n    case Empty\n      return 0\n  end\n")), EvalValue::Int32(9));
    assert_eq!(value(&src("Int", "  let w = wrap(41)\n  return w.v + 1\n")), EvalValue::Int(42));
}

#[test]
fn option_result_constructors_and_helpers() {
    assert_eq!(value(&entry("Int8", "  let x: Int8 = -128\n  return max(min(0, x), -1)\n")), EvalValue::Int8(-1));
    let outcomes = r"function outcome(x: Int) returns Result<Unit, Int>
 if x == 0
  return Ok()
 end
 return Err(42)
end
function statusCode(x: Int) returns Int
 match outcome(x)
 case Ok(v)
  return 0
 case Err(e)
  return e
 end
end";
    for (input, code) in [(0, 0), (1, 42)] {
        let program = format!("{outcomes}\nfunction entry() returns Int\n return statusCode({input})\nend\n");
        assert_eq!(value(&program), EvalValue::Int(code));
    }
    let decls = "choice AppError\n  Config(code: Int)\n  Parse(code: Int)\nend\nfunction parse(x: Int) returns Result<Int, AppError>\n  if x < 0\n    return Err(Parse(code: x))\n  end\n  return Ok(x * 2)\nend\nfunction load(x: Int) returns Result<Int, AppError>\n  let v = try withContext(parse(x), Config(code: 7))\n  return Ok(v + 1)\nend\nfunction code(r: Result<Int, AppError>) returns Int\n  match r\n    case Ok(v)\n      return v\n    case Err(e)\n      match e\n        case Config(code)\n          return 1000 + code\n        case Parse(code)\n          return 2000 + code\n      end\n  end\nend\n";
    let src = |ret: &str, body: &str| format!("{decls}{}", entry(ret, body));
    assert_eq!(value(&src("Int", "  return code(load(5))\n")), EvalValue::Int(11));
    assert_eq!(value(&src("Int", "  return code(load(-3))\n")), EvalValue::Int(1007));
    assert_eq!(value(&src("Int", "  let empty: Option<Int> = None\n  return code(okOr(empty, Parse(code: 4)))\n")), EvalValue::Int(2004));
    assert_eq!(value(&src("Int", "  return code(okOr(Some(8), Parse(code: 4)))\n")), EvalValue::Int(8));
    assert_eq!(
        value(&src("Bool", "  let a: Option<Int> = Some(1)\n  let b: Option<Int> = None\n  return isSome(a) and isNone(b) and isOk(parse(1)) and isErr(parse(-1)) and not isSome(b)\n")),
        EvalValue::Bool(true)
    );
    assert_eq!(value(&src("Int32", "  let o: Option<Int32> = None\n  return unwrapOr(o, 3)\n")), EvalValue::Int32(3));
    assert_eq!(value(&src("Int32", "  let o: Option<Int32> = Some(4)\n  return unwrapOr(o, 3)\n")), EvalValue::Int32(4));
    assert_eq!(value(&src("Int", "  return unwrapOr(parse(-1), 5) + unwrapOr(parse(10), 0)\n")), EvalValue::Int(25));
    assert_eq!(
        value(&src("Option<Int8>", "  return Some(-5)\n")),
        EvalValue::Choice("Option".into(), "Some".into(), vec![EvalValue::Int8(-5)])
    );
}

const NODE: &str = "record Node\n  v: Int\n  next: Option<Own<Node>>\nend\nfunction total(list: Option<Own<Node>>) returns Int effects [alloc]\n  var sum = 0\n  var cur = list\n  var going = true\n  while going\n    match cur\n      case Some(b)\n        let node = unbox(b)\n        sum = sum + node.v\n        cur = node.next\n      case None\n        going = false\n    end\n  end\n  return sum\nend\n";

#[test]
fn own_lists_deep_clone_and_drop_without_recursion() {
    let build = "  var head: Option<Own<Node>> = None\n  for i in 0..500\n    head = Some(own(Node(v: i, next: take head)))\n  end\n";
    let src = format!("{NODE}{}", entry("Int", &format!("{build}  let copy = head\n  return total(head) + total(copy)\n")));
    assert_eq!(value(&src), EvalValue::Int(2 * (0..500).sum::<i64>()));
    let src = format!("{NODE}{}", entry("Bool", &format!("{build}  let copy = head\n  return copy == head and hash(copy) == hash(head)\n")));
    assert_eq!(value(&src), EvalValue::Bool(true));
    // A 20k-node chain is dropped at function exit: dropping must not recurse per node.
    let deep = format!("{NODE}{}", entry("Int", "  var head: Option<Own<Node>> = None\n  for i in 0..20000\n    head = Some(own(Node(v: i, next: take head)))\n  end\n  return 7\n"));
    assert_eq!(
        eval_sal_source(&deep, "entry", 10_000_000).map_err(|e| e.clone()),
        Ok(EvalOutcome::Value(EvalValue::Int(7)))
    );
}

#[test]
fn structural_equality_ordering_and_hash() {
    let decls = "record P\n  b: Int\n  a: Int\nend\nchoice Shape\n  Dot\n  Circle(r: Int)\n  Square(s: Int)\nend\n";
    let src = |ret: &str, body: &str| format!("{decls}{}", entry(ret, body));
    // Declaration order, not field-name order: `b` decides first.
    assert_eq!(value(&src("Bool", "  return P(b: 1, a: 9) < P(b: 2, a: 0)\n")), EvalValue::Bool(true));
    assert_eq!(value(&src("Bool", "  return P(b: 1, a: 9) == P(a: 9, b: 1) and P(b: 1, a: 2) >= P(b: 1, a: 2)\n")), EvalValue::Bool(true));
    assert_eq!(value(&src("Bool", "  return Dot < Circle(r: 0) and Circle(r: 9) < Square(s: 1) and Circle(r: 1) < Circle(r: 2)\n")), EvalValue::Bool(true));
    assert_eq!(
        value(&src("Bool", "  let n: Option<Int> = None\n  let ok: Result<Int, Int> = Ok(9)\n  let err: Result<Int, Int> = Err(0)\n  return n < Some(0) and ok < err and \"ab\" < \"b\" and false < true and [1, 2] < [1, 3]\n")),
        EvalValue::Bool(true)
    );
    let hash = |expr: &str| match value(&src("UInt64", &format!("  return hash({expr})\n"))) {
        EvalValue::UInt64(h) => h,
        other => panic!("hash returned {other:?}"),
    };
    assert_eq!(hash("5"), runtime_hash(&[5]));
    assert_eq!(hash("true"), runtime_hash(&[1]));
    assert_eq!(hash("\"ab\""), runtime_hash(&[2, 97, 98]));
    assert_eq!(hash("P(b: 1, a: 9)"), runtime_hash(&[1, 9]));
    assert_eq!(hash("Circle(r: 4)"), runtime_hash(&[1, 4]));
    assert_eq!(hash("Some(3)"), runtime_hash(&[1, 3]));
    assert_eq!(hash("[7, 8]"), runtime_hash(&[7, 8]));
    assert_eq!(hash("own(6)"), runtime_hash(&[6]));
    assert_eq!(hash("1.50 as Decimal"), hash("1.5 as Decimal"));
    assert_eq!(hash("1.5 as Decimal"), runtime_hash(&[15, 0, 1]));
    assert_eq!(value(&src("UInt64", "  let x: UInt64 = 18446744073709551615\n  return hash(x)\n")), EvalValue::UInt64(runtime_hash(&[-1])));
}

#[test]
fn legacy_handles_keep_int_semantics_and_gain_ordered_maps_sets_queues() {
    let map = "  let m = mapNew()\n  mapSet(m, 5, 50)\n  mapSet(m, 1, 10)\n  mapSet(m, 5, 55)\n";
    assert_eq!(value(&entry("Int", &format!("{map}  return mapKeyAt(m, 0) * 100 + mapValAt(m, 0) + mapLength(m) * 1000\n"))), EvalValue::Int(2555));
    assert_eq!(value(&entry("Int", &format!("{map}  let gone = mapRemove(m, 5)\n  let again = mapRemove(m, 5)\n  return mapKeyAt(m, 0) + mapLength(m) * 10\n"))), EvalValue::Int(11));
    assert_eq!(fault(&entry("Int", &format!("{map}  return mapKeyAt(m, 2)\n"))), SalFault::Bounds);
    assert_eq!(fault(&entry("Int", "  let m = mapNew()\n  return mapGet(m, 3)\n")), SalFault::Bounds);
    let set = "  let s = setNew()\n  let a = setInsert(s, 3)\n  let b = setInsert(s, 1)\n  let c = setInsert(s, 3)\n";
    assert_eq!(value(&entry("Int", &format!("{set}  return a * 100 + b * 10 + c + setGetAt(s, 1) * 1000 + setLength(s) * 10000\n"))), EvalValue::Int(21110));
    assert_eq!(value(&entry("Bool", &format!("{set}  let r = setRemove(s, 3)\n  return r and not setContains(s, 3) and setGetAt(s, 0) == 1\n"))), EvalValue::Bool(true));
    let queue = "  let q = queueNew()\n  let n = queuePush(q, 4)\n  let m = queuePush(q, 9)\n";
    assert_eq!(value(&entry("Int", &format!("{queue}  let first = queuePop(q)\n  return first * 100 + queuePeek(q) * 10 + queueLength(q)\n"))), EvalValue::Int(491));
    assert_eq!(fault(&entry("Int", "  let q = queueNew()\n  return queuePop(q)\n")), SalFault::Bounds);
    // Clones are copy-on-write aliases.
    assert_eq!(value(&entry("Int", &format!("{set}  let t = setClone(s)\n  let d = setInsert(t, 8)\n  return setLength(s) * 10 + setLength(t)\n"))), EvalValue::Int(23));
}

#[test]
fn typed_containers_store_typed_values() {
    let node = "record Node\n  v: Int32\nend\n";
    let src = |ret: &str, body: &str| format!("{node}{}", entry(ret, body));
    assert_eq!(value(&src("Int32", "  let xs: List<Int32> = listNew()\n  listPush(xs, 5)\n  listPush(xs, 6)\n  return listGet(xs, 1)\n")), EvalValue::Int32(6));
    assert_eq!(value(&src("UInt8", "  let xs = listNew<UInt8>()\n  listPush(xs, 250)\n  return listGet(xs, 0)\n")), EvalValue::UInt8(250));
    assert_eq!(value(&src("Int32", "  let m = mapNew<String, Int32>()\n  mapSet(m, \"b\", 2)\n  mapSet(m, \"a\", 1)\n  mapSet(m, \"b\", 3)\n  return mapGet(m, \"b\") * 10 + mapGet(m, mapKeyAt(m, 1))\n")), EvalValue::Int32(31));
    assert_eq!(value(&src("Int32", "  let p = poolNew<Node>()\n  let id = poolAlloc(p, Node(v: 12))\n  let n: Node = poolGet(p, id)\n  return n.v\n")), EvalValue::Int32(12));
    assert_eq!(value(&src("Bool", "  let s: Set<String> = setNew()\n  let a = setInsert(s, \"x\")\n  let b = setInsert(s, \"x\")\n  return a == 1 and b == 0 and setContains(s, \"x\")\n")), EvalValue::Bool(true));
    assert_eq!(value(&src("Int16", "  let q: Queue<Int16> = queueNew()\n  queuePush(q, 7)\n  return queuePop(q)\n")), EvalValue::Int16(7));
    assert_eq!(fault(&src("Int32", "  let xs: List<Int32> = listNew()\n  return listGet(xs, 0)\n")), SalFault::Bounds);
}

#[test]
fn slices_view_arrays_lists_and_strings_with_bounds_traps() {
    let bump = "function bump(edit s: Slice<Int>) returns Unit\n sliceSet(edit s, 0, sliceGet(s, 0) + 10)\nend\n";
    let body = " var a = [1, 2, 3]\n bump(subSliceEdit(asEditSlice(edit a), 1, 2))\n return arrayGet(a, 1)\n";
    assert_eq!(value(&format!("{bump}{}", entry("Int", body))), EvalValue::Int(12));
    assert_eq!(fault(&format!("{bump}{}", entry("Int", &body.replace("1, 2))", "1, 4))")))), SalFault::Bounds);
    let sum = "function sum(s: Slice<Int>) returns Int\n  var total = 0\n  for i in 0..sliceLength(s)\n    total = total + sliceGet(s, i)\n  end\n  return total\nend\n";
    let src = |ret: &str, body: &str| format!("{sum}{}", entry(ret, body));
    assert_eq!(value(&src("Int", "  let arr = [1, 2, 3, 4]\n  let s = asSlice(arr)\n  return sum(s) * 100 + sum(subSlice(s, 1, 3))\n")), EvalValue::Int(1005));
    assert_eq!(value(&src("Int", "  let xs: List<Int> = listNew()\n  listPush(xs, 4)\n  listPush(xs, 5)\n  let s = asSlice(xs)\n  return sum(s) + sliceLength(subSlice(s, 2, 2))\n")), EvalValue::Int(9));
    assert_eq!(fault(&src("Int", "  let arr = [1, 2]\n  let s = asSlice(arr)\n  return sliceGet(s, 2)\n")), SalFault::Bounds);
    assert_eq!(fault(&src("Int", "  let arr = [1, 2]\n  let s = subSlice(asSlice(arr), 2, 1)\n  return 0\n")), SalFault::Bounds);
    assert_eq!(fault(&src("Int", "  let arr = [1, 2]\n  let s = subSlice(asSlice(arr), 0, 3)\n  return 0\n")), SalFault::Bounds);
    assert_eq!(
        value(&entry("Int", "  let hello = \"hello\"\n  let el = \"el\"\n  let a = asStrSlice(hello)\n  let b = strSubSlice(a, 1, 3)\n  let same = strSliceEquals(b, asStrSlice(el)) and b == asStrSlice(el)\n  if same\n    return strSliceLength(b) * 1000 + strSliceByteAt(b, 0)\n  end\n  return 0\n")),
        EvalValue::Int(2101)
    );
    assert_eq!(fault(&entry("Int", "  let hi = \"hi\"\n  let a = asStrSlice(hi)\n  return strSliceByteAt(a, 2)\n")), SalFault::Bounds);
    assert_eq!(fault(&entry("Int", "  let hi = \"hi\"\n  let a = asStrSlice(hi)\n  let b = strSubSlice(a, 1, 5)\n  return 0\n")), SalFault::Bounds);
}

#[test]
fn p1_2_generic_substitution_and_static_local_types_keep_narrow_literals() {
    let decls = "record Box<a>\n  value: a\nend\nfunction make_list<a>(x: a) returns List<a> effects [alloc]\n  let xs: List<a> = listNew()\n  listPush(xs, x)\n  return xs\nend\nfunction replace<a>(b: Box<a>, v: a) returns Box<a>\n  return Box(value: v)\nend\n";
    let src = |body: &str| format!("{decls}{}", entry("Int32", body));
    assert_eq!(value(&src("  let xs = make_list<Int32>(1)\n  listPush(xs, 2)\n  return listGet(xs, 1) + (1 as Int32)\n")), EvalValue::Int32(3));
    assert_eq!(value(&src("  let o: Option<Int32> = None\n  let y = unwrapOr(o, 2)\n  return y\n")), EvalValue::Int32(2));
    assert_eq!(value(&src("  let r: Result<Int32, Int> = Err(5)\n  let y = unwrapOr(r, 2)\n  return y\n")), EvalValue::Int32(2));
    assert_eq!(value(&src("  let b = replace(Box<Int32>(value: 1), 2)\n  return b.value + (1 as Int32)\n")), EvalValue::Int32(3));
}

#[test]
fn p1_6_deep_own_chains_convert_to_host_values_iteratively() {
    let src = format!("{NODE}{}", entry("Option<Own<Node>>", "  var head: Option<Own<Node>> = None\n  for i in 0..20000\n    head = Some(own(Node(v: i, next: take head)))\n  end\n  return head\n"));
    let Ok(EvalOutcome::Value(mut cur)) = eval_sal_source(&src, "entry", 10_000_000) else { panic!("deep chain did not evaluate") };
    let mut depth = 0;
    while let EvalValue::Choice(_, variant, mut payload) = cur {
        if variant == "None" {
            break;
        }
        let Some(EvalValue::Record(_, mut fields)) = payload.pop() else { panic!("Some(node) at depth {depth}") };
        assert_eq!(fields.get("v"), Some(&EvalValue::Int(19_999 - depth)));
        cur = fields.remove("next").unwrap_or(EvalValue::Unit);
        depth += 1;
    }
    assert_eq!(depth, 20_000);
}

#[test]
fn defer_redteam_shadow_branch_and_scope() {
    let shadow_src = r#"
record Cell
  v: Int
end
function bugDiff(edit out: Cell) returns Int
  var x: Int = 10
  defer out.v = x + 1
  let x: String = "boom"
  return 0
end
function diffShadow() returns Int
  var c = Cell(v: 0)
  let r = bugDiff(edit c)
  return r + c.v
end
function bugClosure(edit out: Cell) returns Int
  var x: Int = 10
  let f = function() returns Int do return x end
  defer out.v = f()
  let x: Cell = Cell(v: 77)
  return x.v * 0
end
function closureShadow() returns Int
  var c = Cell(v: 0)
  let r = bugClosure(edit c)
  return r + c.v
end
function sameShadowHelper(edit out: Cell) returns Int
  var x: Int = 10
  defer out.v = x
  let x: Int = 99
  return x
end
function sameShadow() returns Int
  var c = Cell(v: 0)
  let r = sameShadowHelper(edit c)
  return r * 100 + c.v
end
function branchVal() returns Int
  var out = Cell(v: 0)
  let r = if true
    defer out.v = out.v * 10 + 2
    out.v = out.v * 10 + 1
    out.v
  else
    0
  end
  return r * 100 + out.v
end
function branchRetHelper(edit out: Cell) returns Int
  let _ = if true
    defer out.v = 99
    return out.v
  else
    0
  end
  return 0
end
function branchRet() returns Int
  var c = Cell(v: 5)
  let r = branchRetHelper(edit c)
  return r * 1000 + c.v
end
function scopeIso() returns Int
  var out = Cell(v: 0)
  let x = 10
  defer out.v = x
  defer let x = 99
  return 0
end
function scopeIsoRun() returns Int
  var c = Cell(v: 0)
  let x = 10
  let r = if true
    defer c.v = x
    defer let x = 99
    0
  else
    1
  end
  return r + c.v
end
function quantDefer(c: Bool) returns Int
  defer if true
    let k = -5
    assert(forall k in 0..3 => k >= 0)
  end
  if c
    return 1
  end
  return 2
end
function quantDeferRun() returns Int
  return quantDefer(true) * 10 + quantDefer(false)
end
"#;
    for (fn_name, want) in [
        ("diffShadow", 11),
        ("closureShadow", 10),
        ("sameShadow", 9910),
        ("branchVal", 112),
        ("branchRet", 5099),
        ("scopeIsoRun", 10),
        ("quantDeferRun", 12),
    ] {
        let got = eval_sal_source(shadow_src, fn_name, 100_000).expect(fn_name);
        assert_eq!(got, EvalOutcome::Value(EvalValue::Int(want)), "{fn_name}");
    }
}

#[test]
fn defer_redteam_outer_param_and_fn_shadow_in_inner_block() {
    let src = concat!(
        "record Cell\n  v: Int\nend\nfunction makeFn(k: Int) returns Fn() returns Int\n  return function() returns Int do\n    return k\n  end\nend\n",
        "function paramShadowH(edit out: Cell, x: Int) returns Int\n  if true\n    defer out.v = x\n    let x: Int = 99\n    return x\n  end\n  return 0\nend\n",
        "function paramShadow() returns Int\n  var c = Cell(v: 0)\n  let r = paramShadowH(edit c, 10)\n  return r * 100 + c.v\nend\n",
        "function localShadow() returns Int\n  var c = Cell(v: 0)\n  let x = 10\n  let r = if true\n    defer c.v = x\n    let x: Int = 99\n    x\n  else\n    0\n  end\n  return r * 100 + c.v\nend\n",
        "function fnOverFnH(edit out: Cell) returns Int\n  let f: Fn() returns Int = makeFn(10)\n  defer out.v = f()\n  let f: Fn() returns Int = makeFn(99)\n  return f()\nend\n",
        "function fnOverFn() returns Int\n  var c = Cell(v: 0)\n  let r = fnOverFnH(edit c)\n  return r * 100 + c.v\nend\n",
        "function fnOverIntH(edit out: Cell) returns Int\n  let f: Int = 10\n  defer out.v = f\n  let f: Fn() returns Int = makeFn(99)\n  return f()\nend\n",
        "function fnOverInt() returns Int\n  var c = Cell(v: 0)\n  let r = fnOverIntH(edit c)\n  return r * 100 + c.v\nend\n",
        "function applyF(f: Fn(Int) returns Int, x: Int) returns Int\n  return f(x)\nend\n",
        "function closureInDeferH(edit out: Cell) returns Int\n  let base = 6\n  defer out.v = applyF(function(k: Int) returns Int do\n    return k + base\n  end, 4)\n  return 99\nend\n",
        "function closureInDefer() returns Int\n  var c = Cell(v: 0)\n  let r = closureInDeferH(edit c)\n  return r * 100 + c.v\nend\n",
    );
    for fn_name in ["paramShadow", "localShadow", "fnOverFn", "fnOverInt", "closureInDefer"] {
        let got = eval_sal_source(src, fn_name, 100_000).expect(fn_name);
        assert_eq!(got, EvalOutcome::Value(EvalValue::Int(9910)), "{fn_name}");
    }
}

/// Child-handle ownership shared with the native runtime (`sal-native` `p114_sal7_parity`).
const SLOT_DECLS: &str = "record Holder\n  xs: List<Int>\n  n: Int\nend\nchoice Job\n  Idle\n  Work(id: Int, items: List<Int>)\nend\n";

#[test]
fn container_child_refcounts_peek_aliases_and_stale_pool_free_match_native() {
    let src = |body: &str| format!("{SLOT_DECLS}{}", entry("Int", body));
    // A clone is one more alias of the buffer; dropping it gives the count back.
    let clone = "  let xs: List<Int> = listNew()\n  let ys = listClone(xs)\n  let r = listRefCount(xs)\n  listDrop(ys)\n  return r * 10 + listRefCount(xs)\n";
    assert_eq!(value(&src(clone)), EvalValue::Int(21));
    // Two stored copies retain `inner` (3); the clone's `CoW` split retains both and the
    // overwrite releases one (4); a borrowed read takes an alias (5); the drops release all
    // but the caller's own reference (1): native `holderRc` is 345.
    let holder = "  let inner: List<Int> = listNew()\n  let other: List<Int> = listNew()\n  let hs: List<Holder> = listNew()\n\
  listPush(hs, Holder(xs: inner, n: 1))\n  listPush(hs, Holder(xs: inner, n: 2))\n  let r1 = listRefCount(inner)\n  let copy = listClone(hs)\n\
  listSet(copy, 0, Holder(xs: other, n: 3))\n  let r2 = listRefCount(inner)\n  let a = listGet(hs, 0)\n  let r = r1 * 100 + r2 * 10 + listRefCount(inner)\n\
  listDrop(a.xs)\n  listDrop(copy)\n  listDrop(hs)\n  listDrop(other)\n  return r * 10 + listRefCount(inner)\n";
    assert_eq!(value(&src(holder)), EvalValue::Int(3451));
    // The stored `Work` child is an alias, so later pushes to `items` miss it; dropping the
    // peeked child's alias leaves the stored child live for the pop (3000 + 200 + 20 + 5).
    let queue = "  let q: Queue<Job> = queueNew()\n  let items: List<Int> = listNew()\n  listPush(items, 4)\n  listPush(items, 5)\n\
  queuePush(q, Work(id: 3, items: items))\n  listPush(items, 6)\n  var r = 0\n  let p = queuePeek(q)\n  match p\n    case Work(id, xs)\n\
      r = id * 1000 + listLength(xs) * 100 + listRefCount(xs) * 10\n      listDrop(xs)\n    case Idle\n      r = -1\n  end\n\
  let j = queuePop(q)\n  match j\n    case Work(id, xs)\n      r = r + listGet(xs, 1)\n      listDrop(xs)\n    case Idle\n      r = -2\n  end\n\
  queueDrop(q)\n  listDrop(items)\n  return r\n";
    assert_eq!(value(&src(queue)), EvalValue::Int(3225));
    // A stale or already-freed `Id` is `false` (`sal_rt_pool_free`), not a fault.
    let pool = "  let p: Pool<Int> = poolNewBounded(2)\n  let a = poolAlloc(p, 7)\n  var r = 0\n  if poolFree(p, a)\n    r = 10\n  end\n\
  if poolFree(p, a)\n    r = r + 1\n  end\n  let b = poolAlloc(p, 8)\n  if poolFree(p, a)\n    r = r + 100\n  end\n  return r + poolLength(p) + poolGet(p, b)\n";
    assert_eq!(value(&src(pool)), EvalValue::Int(19));
}

/// Native parity of `SAL-7` slots and stale handles: a bare `List` element owns one alias (as
/// `container_layout.rs` stores it), `bytesDrop` / `poolDrop` return `Bool`, `poolNewBounded(-1)`
/// traps, a stale or foreign `Id` is `false` for `poolSet` / `poolFree`, and an op on a dropped
/// non-null handle faults.
#[test]
fn nested_containers_drops_and_stale_handles_match_native() {
    // Push retains (2); the clone's `CoW` split and the push retain twice (4); the two drops
    // release every child the buffers own (1).
    let nested = "  let inner: List<Int> = listNew()\n  listPush(inner, 4)\n  let outer: List<List<Int>> = listNew()\n  listPush(outer, inner)\n\
  let r = listRefCount(inner)\n  let copy = listClone(outer)\n  listPush(copy, inner)\n  let r2 = listRefCount(inner)\n  listDrop(copy)\n  listDrop(outer)\n\
  return r * 100 + r2 * 10 + listRefCount(inner)\n";
    assert_eq!(value(&entry("Int", nested)), EvalValue::Int(241));
    let drops = "  let b = bytesNew()\n  let p: Pool<Int> = poolNew()\n  return bytesDrop(b) and poolDrop(p)\n";
    assert_eq!(value(&entry("Bool", drops)), EvalValue::Bool(true));
    let negative = "  let n = 0 - 1\n  let p: Pool<Int> = poolNewBounded(n)\n  return poolCapacity(p)\n";
    assert_eq!(fault(&entry("Int", negative)), SalFault::Bounds);
    let pools = "  let p: Pool<Int> = poolNewBounded(2)\n  let q: Pool<Int> = poolNewBounded(2)\n  let a = poolAlloc(p, 7)\n  let f = poolAlloc(q, 8)\n  var r = 0\n\
  if poolSet(q, a, 9)\n    r = 1\n  end\n  if poolFree(q, a)\n    r = r + 2\n  end\n  if poolFree(p, a)\n    r = r + 10\n  end\n  if poolSet(p, a, 9)\n    r = r + 100\n  end\n\
  return r * 10 + poolLength(p) + poolLength(q) + poolGet(q, f)\n";
    assert_eq!(value(&entry("Int", pools)), EvalValue::Int(109));
    for body in [
        "  let xs: List<Int> = listNew()\n  listDrop(xs)\n  return listLength(xs)\n",
        "  let xs: List<Int> = listNew()\n  listDrop(xs)\n  if listDrop(xs)\n    return 1\n  end\n  return 0\n",
        "  let m: Map<Int, Int> = mapNew()\n  mapDrop(m)\n  return mapLength(m)\n",
        "  let q: Queue<Int> = queueNew()\n  queueDrop(q)\n  return queuePush(q, 1)\n",
        "  let p: Pool<Int> = poolNew()\n  poolDrop(p)\n  return poolLength(p)\n",
    ] {
        assert_eq!(fault(&entry("Int", body)), SalFault::StaleHandle, "{body}");
    }
}

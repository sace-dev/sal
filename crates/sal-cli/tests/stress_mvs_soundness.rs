//! Regression tests for stress wave 2B findings in the `sal-core` checker (MVS soundness of
//! containers, slices and loop moves; closure, pool and `Id` rules). Each finding has
//! rejection tests for the exploit and acceptance (and, where it runs, `sal run`) tests for
//! the valid code around it:
//! P0-14a closures mutating under a live `Slice`, P0-14b mutating `read` containers (and their
//! copies), P0-14c `take` of an outer binding inside a loop, P1-18 first-class `edit`-capturing
//! closures, P1-19 self-referential closure captures, P1-28c bare `Pool` container elements,
//! P2-17 `==` on `Id<T>`, final audit P0-A1 `bytesDrop` / `poolDrop` of `read` handles and
//! P0-A2 bare `Bytes` container elements.

use sal_core::{check_module, parse_module};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static MVS_SEQ: AtomicU64 = AtomicU64::new(0);

fn mvs_diags(src: &str) -> Vec<String> {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    match check_module(&module) {
        Ok(()) => Vec::new(),
        Err(e) => e.diagnostics.into_iter().map(|d| format!("{}:{} {}", d.line, d.col, d.message)).collect(),
    }
}

fn mvs_ok(src: &str) {
    let found = mvs_diags(src);
    assert!(found.is_empty(), "expected OK, got {found:#?}\n{src}");
}

fn mvs_err(src: &str, needle: &str) {
    let found = mvs_diags(src);
    assert!(found.iter().any(|d| d.contains(needle)), "expected `{needle}`, got {found:#?}\n{src}");
}

/// Owns a temporary directory for one `sal run` source file.
struct MvsDir(PathBuf);

impl Drop for MvsDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `sal run <src> <entry> <args..>`'s printed result for a source that must check clean.
fn mvs_run(src: &str, entry: &str, args: &[&str]) -> String {
    mvs_ok(src);
    let n = MVS_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = MvsDir(std::env::temp_dir().join(format!("sal_mvs_{}_{n}", std::process::id())));
    fs::create_dir_all(&dir.0).expect("create temp dir");
    let file = dir.0.join("mvs.sal");
    fs::write(&file, src).expect("write .sal source");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).arg("run").arg(&file).arg(entry).args(args).output().expect("run sal");
    let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert!(out.status.success(), "sal run {entry} {args:?} failed:\n{text}\n{src}");
    let line = text.lines().find(|l| l.starts_with(&format!("{entry}("))).unwrap_or_default();
    line.rsplit(" = ").next().unwrap_or_default().trim().to_string()
}

const APPLY: &str = "function apply(f: Fn() returns Unit effects [alloc]) returns Int effects [alloc]\n  f()\n  return 0\nend\n";

#[test]
fn p0_14a_closures_never_mutate_storage_a_live_slice_borrows() {
    let list = |tail: &str| {
        format!("{APPLY}function f() returns Int effects [alloc]\n  let mut xs: List<Int> = listNew()\n  listPush(xs, 1)\n  let g = function() returns Unit effects [alloc] do\n    listPush(xs, 2)\n  end\n{tail}end\n")
    };
    let needle = "while slice `s` borrows it";
    mvs_err(&list("  let s = asSlice(xs)\n  g()\n  return sliceGet(s, 0)\n"), needle);
    mvs_err(&list("  let s = asSlice(xs)\n  let _ = apply(g)\n  return sliceGet(s, 0)\n"), needle);
    mvs_err(
        "function f() returns Int\n  let mut a = [1, 2, 3]\n  let g = function() returns Unit do\n    arraySet(edit a, 0, 9)\n  end\n  let s = asSlice(a)\n  g()\n  return sliceGet(s, 0)\nend\n",
        "cannot call a closure that edits `a` while slice `s` borrows it",
    );
    // A closure created under the slice may not capture the storage to mutate it either.
    mvs_err(
        "function f() returns Int effects [alloc]\n  let mut xs: List<Int> = listNew()\n  let s = asSlice(xs)\n  let g = function() returns Unit effects [alloc] do\n    listPush(xs, 2)\n  end\n  g()\n  return sliceLength(s)\nend\n",
        needle,
    );
    // Mutating a captured container needs a mutable binding, like any other `edit` capture.
    mvs_err(
        "function f() returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  let g = function() returns Unit effects [alloc] do\n    listPush(xs, 2)\n  end\n  g()\n  return listLength(xs)\nend\n",
        "cannot capture immutable binding `xs` by `edit`",
    );
    // Once the slice's block ends, the closure runs freely.
    let fine = list("  let mut n = 0\n  if n == 0\n    let s = asSlice(xs)\n    n = sliceGet(s, 0)\n  end\n  g()\n  let _ = apply(g)\n  return n * 10 + listLength(xs)\n");
    assert_eq!(mvs_run(&fine, "f", &[]), "13");
}

#[test]
fn p0_14b_read_containers_and_their_copies_are_never_mutated() {
    let needle = "cannot mutate read-only `c";
    for (params, call) in [
        ("c: List<Int>", "listPush(c, 1)"), ("c: List<Int>", "listSet(c, 0, 1)"), ("c: List<Int>", "listDrop(c)"),
        ("c: Map<Int, Int>", "mapSet(c, 1, 2)"), ("c: Map<Int, Int>", "mapRemove(c, 1)"), ("c: Set<Int>", "setInsert(c, 1)"),
        ("c: Set<Int>", "setRemove(c, 1)"), ("c: Queue<Int>", "queuePush(c, 1)"), ("c: Queue<Int>", "queuePop(c)"),
        ("c: Pool<Int>", "poolAlloc(c, 1)"), ("c: Pool<Int>, k: Id<Int>", "poolFree(c, k)"), ("c: Pool<Int>, k: Id<Int>", "poolSet(c, k, 2)"),
        ("c: Bytes", "bytesPush(c, 7)"), ("c: Bytes", "bytesSet(c, 0, 7)"),
    ] {
        mvs_err(&format!("function f({params}) returns Int effects [alloc]\n  let _ = {call}\n  return 0\nend\n"), needle);
    }
    let read = |body: &str| format!("record Holder\n  items: List<Int>\nend\nfunction same(xs: List<Int>) returns List<Int>\n  return xs\nend\nfunction f(xs: List<Int>, h: Holder, o: Option<List<Int>>) returns Int effects [alloc]\n{body}  return 0\nend\n");
    let ro = "read-only";
    mvs_err(&read("  let ys = xs\n  listPush(ys, 1)\n"), "cannot mutate read-only `ys");
    mvs_err(&read("  let mut ys: List<Int> = listNew()\n  ys = xs\n  listPush(ys, 1)\n"), ro);
    mvs_err(&read("  listPush(h.items, 1)\n"), "cannot mutate read-only `h");
    mvs_err(&read("  let r = Holder(items: xs)\n  listPush(r.items, 1)\n"), ro);
    mvs_err(&read("  let ys = same(xs)\n  listPush(ys, 1)\n"), ro);
    mvs_err(&read("  match o\n    case Some(l)\n      listPush(l, 1)\n    case None\n      listPush(xs, 2)\n  end\n"), ro);
    // Handing the caller's storage on by `edit` or `take` mutates it just the same.
    let pass = "function grow(edit ys: List<Int>) returns Int effects [alloc]\n  return listPush(ys, 1)\nend\nfunction sink(take ys: List<Int>) returns Int effects [alloc]\n  return listPush(ys, 1)\nend\n";
    mvs_err(&format!("{pass}function f(xs: List<Int>) returns Int effects [alloc]\n  let mut ys = xs\n  return grow(edit ys)\nend\n"), "cannot pass by `edit` read-only `ys");
    mvs_err(&format!("{pass}function f(xs: List<Int>) returns Int effects [alloc]\n  return sink(take xs)\nend\n"), "cannot move (`take`) read-only `xs");
    // A closure body only reads its `read` captures: no mutation through a copy of one.
    mvs_err("function f(xs: List<Int>) returns Int effects [alloc]\n  let g = function() returns Int effects [alloc] do\n    return listPush(xs, 1)\n  end\n  return g()\nend\n", "cannot capture immutable binding `xs` by `edit`");
    mvs_err("function f() returns Int effects [alloc]\n  let mut xs: List<Int> = listNew()\n  let g = function() returns Int effects [alloc] do\n    let ys = xs\n    return listPush(ys, 1)\n  end\n  return g()\nend\n", ro);
    // Owned containers stay mutable: locals (`let` handles included), `edit` / `take`
    // parameters, copies made with `listClone`, and elements read out of a `read` container.
    mvs_ok(&format!("{pass}record Holder\n  xs: List<Int>\nend\nfunction f(xs: List<Int>, hs: List<Holder>) returns Int effects [alloc]\n  let ys = listClone(xs)\n  listPush(ys, 1)\n  let zs: List<Int> = listNew()\n  let alias = zs\n  listPush(alias, 2)\n  let h = listGet(hs, 0)\n  listPush(h.xs, 5)\n  let legacy = listNew()\n  let _ = listPush(legacy, 3)\n  let mut ws: List<Int> = listNew()\n  let _ = grow(edit ws)\n  return sink(take ys) + listLength(zs)\nend\n"));
    let cow = "function bump(edit xs: List<Int>) returns Int effects [alloc]\n  return listPush(xs, 7)\nend\nfunction peek(xs: List<Int>) returns Int effects [alloc]\n  let mine = listClone(xs)\n  listPush(mine, 9)\n  return listLength(mine)\nend\nfunction f(n: Int) returns Int effects [alloc]\n  let mut xs: List<Int> = listNew()\n  listPush(xs, n)\n  let grown = peek(xs)\n  let _ = bump(edit xs)\n  return grown * 100 + listLength(xs) * 10 + listGet(xs, 1)\nend\n";
    assert_eq!(mvs_run(cow, "f", &["4"]), "227", "`peek` grows its own clone; `bump` edits the caller's list");
}

const CONSUME: &str = "function consume(take xs: List<Int>) returns Int effects [alloc]\n  return listLength(xs)\nend\n";

#[test]
fn p0_14c_outer_bindings_moved_in_a_loop_stay_moved() {
    let lp = |body: &str| format!("{CONSUME}function f(n: Int) returns Int effects [alloc]\n  let xs: List<Int> = listNew()\n  listPush(xs, 1)\n  let mut t = 0\n  let mut i = 0\n{body}  return t\nend\n");
    let back = "is moved (`take`) inside a";
    mvs_err(&lp("  while i < n\n    t = t + consume(take xs)\n    i = i + 1\n  end\n"), back);
    mvs_err(&lp("  for k in 0..n\n    t = t + consume(take xs)\n  end\n"), back);
    mvs_err(&lp("  while consume(take xs) > i\n    i = i + 1\n  end\n"), back);
    mvs_err(&lp("  for k in 0..n\n    if k == 1\n      t = consume(take xs)\n      continue\n    end\n  end\n"), "`continue` would use it again after the move");
    // A move on a `break` (or back-edge) path leaves the binding moved after the loop.
    mvs_err(&lp("  for k in 0..n\n    if k == 2\n      t = consume(take xs)\n      break\n    end\n  end\n  t = t + listLength(xs)\n"), "use of moved value `xs`");
    mvs_err(&lp("  while i < n\n    if i == 2\n      t = consume(take xs)\n      break\n    end\n    i = i + 1\n  end\n  t = t + consume(take xs)\n"), "use of moved value `xs`");
    // Nested loops report the move once.
    let nested = mvs_diags(&lp("  for a in 0..n\n    for b in 0..n\n      t = t + consume(take xs)\n    end\n  end\n"));
    assert_eq!(nested.iter().filter(|d| d.contains(back)).count(), 1, "{nested:#?}");
    // Fresh per-iteration bindings, and moves right before `break` / `return`, are fine.
    let fine = lp("  for k in 0..n\n    let ys: List<Int> = listNew()\n    listPush(ys, k)\n    t = t + consume(take ys)\n    if k == 2\n      t = t + 10 * consume(take xs)\n      break\n    end\n  end\n  while i < n\n    let zs: List<Int> = listNew()\n    if i == 3\n      return t + consume(take zs)\n    end\n    i = i + 1\n  end\n");
    assert_eq!(mvs_run(&fine, "f", &["5"]), "13");
    assert_eq!(mvs_run(&fine, "f", &["2"]), "2");
}

#[test]
fn p1_18_edit_capturing_closures_are_never_first_class_values() {
    let edit = |n: i32| format!("function(x: Int) returns Int do\n    counter = counter + {n} * x\n    return counter\n  end");
    let read = "function(x: Int) returns Int do\n    return x\n  end";
    let fx = |body: String| format!("function f(c: Bool) returns Int\n  let mut counter = 0\n{body}\n  return g(5)\nend\n");
    let first_class = "by `edit` cannot be an `if` / `match` result";
    mvs_err(&fx(format!("  let g = if c\n    {}\n  else\n    {read}\n  end", edit(1))), first_class);
    mvs_err(&fx(format!("  let o: Option<Int> = Some(1)\n  let g = match o\n    case Some(v)\n      {}\n    case None\n      {read}\n  end", edit(1))), first_class);
    mvs_err(&fx(format!("  let mut g = {}\n  g = {read}", edit(1))), "cannot re-assign `g`");
    mvs_err(&fx(format!("  let mut g = {read}\n  g = {}", edit(1))), "cannot be assigned to a variable");
    mvs_err(&fx(format!("  let g = {}\n  let h = Some(g)", edit(1))), "is stored in a record, choice or container");
    mvs_err("function mk() returns Fn(Int) returns Int\n  let mut counter = 0\n  return function(x: Int) returns Int do\n    counter = counter + x\n    return counter\n  end\nend\n", "is returned");
    // Static closures (`let`, a never re-assigned `var`, a direct argument) keep working.
    let bump = |var: &str, n: i32| format!("function(x: Int) returns Int do\n    {var} = {var} + {n} * x\n    return {var}\n  end");
    let ok = format!(
        "function twice(f: Fn(Int) returns Int) returns Int\n  return f(1) + f(2)\nend\n\
function f(c: Int) returns Int\n  let mut a = 0\n  let mut b = 0\n  let mut d = 0\n  let g = {}\n  let mut h = {}\n  let picked = if c > 0\n    g(5)\n  else\n    h(5)\n  end\n  let t = twice({})\n  return picked * 1000 + t * 100 + a * 10 + b + d\nend\n",
        bump("a", 1), bump("b", 2), bump("d", 3)
    );
    assert_eq!(mvs_run(&ok, "f", &["1"]), "6259", "g(5) = 5; twice adds 3 then 6 to `d` (3 + 9 = 12)");
    assert_eq!(mvs_run(&ok, "f", &["0"]), "11219", "h(5) = 10 edits `b` instead");
}

#[test]
fn p1_19_self_referential_closure_captures_are_never_first_class() {
    let own = "of its own type";
    let twice = "function twice(take f: Fn(Int) returns Int) returns Fn(Int) returns Int\n  return function(x: Int) returns Int do\n    return f(f(x))\n  end\nend\n";
    mvs_err(&format!("{twice}function main(n: Int) returns Int\n  let inc = function(x: Int) returns Int do\n    return x + 1\n  end\n  let t = twice(take inc)\n  let u = twice(take t)\n  return u(n)\nend\n"), own);
    mvs_err("record Box\n  f: Fn(Int) returns Int\nend\nfunction main(n: Int) returns Int\n  let b = Box(f: function(x: Int) returns Int do\n    return x + 1\n  end)\n  let g = function(x: Int) returns Int do\n    return b.f(x) * 2\n  end\n  let h = Box(f: g)\n  return h.f(n)\nend\n", "is stored in a record");
    mvs_err("function main(n: Int) returns Int\n  let base = function(x: Int) returns Int do\n    return x + 1\n  end\n  let mut f: Fn(Int) returns Int = base\n  let g = function(x: Int) returns Int do\n    return f(x) * 2\n  end\n  f = g\n  return f(n)\nend\n", "cannot assign to `f` while closure `g` captures it");
    // Locally called (static) compositions, and captures of other `Fn` types, are fine.
    let ok = "function main(n: Int) returns Int\n  let f = function(x: Int) returns Int do\n    return x + 1\n  end\n  let g = function(x: Int) returns Int do\n    return f(x) * 2\n  end\n  let o: Option<Fn(Int) returns Int> = Some(f)\n  let h = function(x: Int) returns Int do\n    return match o\n      case Some(k)\n        k(x) + 1\n      case None\n        0\n    end\n  end\n  let thunk = function() returns Int do\n    return g(n)\n  end\n  return h(n) * 100 + thunk()\nend\n";
    assert_eq!(mvs_run(ok, "main", &["3"]), "508", "h(3) = f(3) + 1; thunk() = g(3)");
}

#[test]
fn p1_28c_containers_never_hold_bare_pools() {
    let needle = "cannot hold `Pool` handle";
    for ty in ["List<Pool<Int>>", "Map<Int, Pool<Int>>", "Queue<Pool<Int>>", "Pool<Pool<Int>>", "Set<Pool<Int>>"] {
        mvs_err(&format!("function f(c: {ty}) returns Int\n  return 0\nend\n"), needle);
    }
    mvs_err("function f() returns Int effects [alloc]\n  let ps: List<Pool<Int>> = listNew()\n  return listLength(ps)\nend\n", needle);
    mvs_ok("function f(p: Pool<Int>, ids: List<Id<Int>>, m: Map<Int, Id<Int>>) returns Int\n  return listLength(ids) + mapLength(m) + poolLength(p)\nend\n");
}

#[test]
fn p2_17_pool_ids_compare_as_opaque_tokens() {
    let decls = "record Bag\n  items: List<Int>\n  tags: Map<Int, Int>\nend\n";
    let src = format!(
        "{decls}function same(a: Id<Bag>, b: Id<Bag>) returns Bool\n  return a == b\nend\n\
function f(n: Int) returns Int effects [alloc]\n  let p: Pool<Bag> = poolNew()\n  let a = poolAlloc(p, Bag(items: listNew(), tags: mapNew()))\n  let b = poolAlloc(p, Bag(items: listNew(), tags: mapNew()))\n  if same(a, b)\n    return 1\n  end\n  if a != b and a == a\n    return 2 + n\n  end\n  return 3\nend\n"
    );
    assert_eq!(mvs_run(&src, "f", &["5"]), "7");
    // Only equality: an `Id` still has no order or hash, and its pool no equality at all.
    mvs_err(&format!("{decls}function f(a: Id<Bag>, b: Id<Bag>) returns Bool\n  return a < b\nend\n"), "no structural");
    mvs_err(&format!("{decls}function f(p: Pool<Bag>, q: Pool<Bag>) returns Bool\n  return p == q\nend\n"), "no structural equality");
}

/// Final audit P0-A1: `bytesDrop` / `poolDrop` free the handle they get, so a `read` buffer or
/// pool (or a copy of one) is never dropped, and a closure that drops a captured handle captures
/// it by `edit` (so it is never a first-class value).
#[test]
fn final_p0_a1_drops_never_free_read_handles() {
    let needle = "cannot mutate read-only `c";
    for (params, call) in [("c: Bytes", "bytesDrop(c)"), ("c: Pool<Int>", "poolDrop(c)")] {
        mvs_err(&format!("function f({params}) returns Int effects [alloc]\n  let _ = {call}\n  return 0\nend\n"), needle);
        mvs_err(&format!("function f({params}) returns Int effects [alloc]\n  let d = c\n  let _ = {}\n  return 0\nend\n", call.replace("(c)", "(d)")), "cannot mutate read-only `d");
    }
    mvs_err("function f() returns Int effects [alloc]\n  let b = bytesNew()\n  let g = function() returns Bool effects [alloc] do\n    return bytesDrop(b)\n  end\n  let _ = g()\n  return 0\nend\n", "cannot capture immutable binding `b` by `edit`");
    let closure = |body: &str| format!("function f(c: Bool) returns Bool effects [alloc]\n  let mut p: Pool<Int> = poolNew()\n  let g = if c\n    function() returns Bool effects [alloc] do\n      {body}\n    end\n  else\n    function() returns Bool effects [alloc] do\n      return false\n    end\n  end\n  return g()\nend\n");
    mvs_err(&closure("return poolDrop(p)"), "by `edit` cannot be an `if` / `match` result");
    mvs_ok(&closure("return poolLength(p) > 0"));
    mvs_ok("function f(edit b: Bytes, edit p: Pool<Int>) returns Int effects [alloc]\n  let x = bytesDrop(b)\n  let y = poolDrop(p)\n  let mine = bytesNew()\n  let z = bytesDrop(mine)\n  return 0\nend\n");
}

/// Final audit P0-A2: a bare `Bytes` buffer has no runtime clone or child kind, so no container
/// stores one (a read out of a `read` `List<Bytes>` would hand out the caller's mutable buffer).
#[test]
fn final_p0_a2_containers_never_hold_bare_bytes() {
    let needle = "cannot hold `Bytes` buffer";
    for ty in ["List<Bytes>", "Map<Int, Bytes>", "Map<Bytes, Int>", "Queue<Bytes>", "Pool<Bytes>", "Set<Bytes>", "List<Secret<Bytes>>"] {
        mvs_err(&format!("function f(c: {ty}) returns Int\n  return 0\nend\n"), needle);
    }
    mvs_err("function f(bs: List<Bytes>) returns Int effects [alloc]\n  let b = listGet(bs, 0)\n  let _ = bytesSet(b, 0, 9)\n  return 0\nend\n", needle);
    mvs_err("function f() returns Int effects [alloc]\n  let bs: List<Bytes> = listNew()\n  return listLength(bs)\nend\n", needle);
    mvs_ok("function f(b: Bytes, xs: List<Int>) returns Int\n  return bytesLength(b) + listLength(xs)\nend\n");
}

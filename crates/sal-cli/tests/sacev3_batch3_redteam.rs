//! Red-team regression tests for Batch 3 (`SAL-2` & `SAL-5`) across parser, linear/view
//! checker, monomorphizer, C11/Rust/JS/Cranelift/LLVM/WASM/Lean backends, and Lean prover.

mod backend_parity;

use std::process::Command;

#[test]
fn sal2_quantified_caller_of_no_ensures_int_helpers() {
    let src = r#"
function idInt(n: Int) returns Int
  return n
end

function subOne(n: Int) returns Int
  if n > 0
    return n - 1
  end
  return 0
end

function caller(s: Slice<Int>, n: Int) returns Int
  requires 0 < n and n <= sliceLength(s)
  requires forall k in 0..n => 0 <= sliceGet(s, k) and sliceGet(s, k) < 100
  ensures 0 <= result and result < 100
  let m = idInt(n)
  return sliceGet(s, subOne(m))
end
"#;
    backend_parity::checked(src);
    if !backend_parity::lean_available() {
        return;
    }
    let dir = backend_parity::temp_dir("rt-sal2-quant");
    std::fs::write(dir.join("q.sal"), src).expect("write q.sal");
    let lean = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["emit", "lean", "--prove=kernel", "-o", "q.lean", "q.sal"])
        .output()
        .expect("emit lean");
    assert!(lean.status.success(), "{}{}", String::from_utf8_lossy(&lean.stdout), String::from_utf8_lossy(&lean.stderr));
    let prove = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "q.sal"])
        .output()
        .expect("sal prove");
    let out = format!("{}{}", String::from_utf8_lossy(&prove.stdout), String::from_utf8_lossy(&prove.stderr));
    assert!(prove.status.success() && out.contains("PROVED  kernel caller#s3"), "{out}");
    let _ = std::fs::remove_dir_all(dir);
}

const SHADOW_PARITY_SRC: &str = r#"
record Cell
  v: Int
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

function branchShadowHelper(edit out: Cell, flag: Bool) returns Int
  var x: Int = 10
  defer out.v = x
  if flag
    let x: Int = 44
    return x
  end
  return 2
end

function ifShadow() returns Int
  var c = Cell(v: 0)
  let r = branchShadowHelper(edit c, true)
  return r * 100 + c.v
end

function forShadowHelper(edit out: Cell) returns Int
  var x: Int = 10
  defer out.v = x
  for x in 0..3
    if x == 2
      return x
    end
  end
  return 0
end

function forShadow() returns Int
  var c = Cell(v: 0)
  let r = forShadowHelper(edit c)
  return r * 100 + c.v
end

function matchShadowHelper(edit out: Cell) returns Int
  var x: Int = 10
  defer out.v = x
  let o: Option<Int> = Some(5)
  match o
    case Some(x)
      return x
    case None
      return 0
  end
end

function matchShadow() returns Int
  var c = Cell(v: 0)
  let r = matchShadowHelper(edit c)
  return r * 100 + c.v
end

function twoDefersShadowHelper(edit out: Cell) returns Int
  var x: Int = 1
  defer out.v = out.v * 10 + x
  let x: Int = 2
  defer out.v = out.v * 10 + x
  let x: Int = 3
  return x
end

function twoDefersShadow() returns Int
  var c = Cell(v: 0)
  let r = twoDefersShadowHelper(edit c)
  return r * 100 + c.v
end
"#;

#[test]
fn sal5_shadow_after_defer_lexical_capture_and_parity() {
    let cases = [
        ("closureShadow", vec![], 10),
        ("sameShadow", vec![], 9910),
        ("ifShadow", vec![], 4410),
        ("forShadow", vec![], 210),
        ("matchShadow", vec![], 510),
        ("twoDefersShadow", vec![], 321),
    ];
    backend_parity::run_all_backends("rt-sal5-shadow", SHADOW_PARITY_SRC, &cases);

    // String shadow (WASM excludes String locals): verify JIT, LLVM O3/Oz, AOT, C11, Rust, JS, Lean #eval.
    let diff_src = "record Cell\n  v: Int\nend\nfunction bugDiff(edit out: Cell) returns Int\n  var x: Int = 10\n  defer out.v = x + 1\n  let x: String = \"boom\"\n  return 0\nend\nfunction diffShadow() returns Int\n  var c = Cell(v: 0)\n  let r = bugDiff(edit c)\n  return r + c.v\nend\n";
    let dir = backend_parity::temp_dir("rt-sal5-shadow-cli");
    let diff_mod = backend_parity::checked(diff_src);
    let diff_cases = [("diffShadow", vec![], 11)];
    assert_eq!(sal_codegen::compile_module_native(&diff_mod).unwrap().call_i64("diffShadow", &[]).unwrap(), 11);
    for opt in [sal_codegen::LlvmOptLevel::O3, sal_codegen::LlvmOptLevel::Oz] {
        let obj = sal_codegen::compile_module_llvm_object(&diff_mod, &sal_codegen::LlvmBuildOptions { opt, ..Default::default() }).unwrap();
        backend_parity::run_object(&format!("diff_{opt:?}"), &dir, &obj.object_bytes, &diff_cases);
    }
    backend_parity::run_object("diff_aot", &dir, &sal_codegen::compile_module_object(&diff_mod).unwrap().object_bytes, &diff_cases);

    let combined = format!("{SHADOW_PARITY_SRC}\n{}", diff_src.lines().skip(3).collect::<Vec<_>>().join("\n"));
    std::fs::write(dir.join("shadow.sal"), &combined).expect("write");
    for args in [&["emit", "c", "shadow.sal"][..], &["emit", "rust", "shadow.sal"], &["emit", "js", "shadow.sal"]] {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(args).output().expect("emit");
        assert!(out.status.success(), "{args:?}: {}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        if args[1] == "c" {
            let c_path = dir.join("shadow.c");
            std::fs::write(&c_path, &out.stdout).expect("write c");
            let cc = Command::new("cc").args(["-fsyntax-only", c_path.to_str().unwrap()]).output().expect("cc");
            assert!(cc.status.success(), "cc failed: {}", String::from_utf8_lossy(&cc.stderr));
        }
        if args[1] == "js" && Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
            let mut body = String::from_utf8_lossy(&out.stdout).into_owned();
            body.push_str("\nif (diffShadow()!==11n||closureShadow()!==10n||sameShadow()!==9910n||ifShadow()!==4410n||forShadow()!==210n||matchShadow()!==510n||twoDefersShadow()!==321n) process.exit(1);\n");
            let js = dir.join("shadow.mjs");
            std::fs::write(&js, body).expect("js");
            assert!(Command::new("node").arg(&js).status().expect("node").success());
        }
    }
    if backend_parity::lean_available() {
        let no_closure = "record Cell\n  v: Int\nend\nfunction helper(edit out: Cell) returns Int\n  var x: Int = 10\n  defer out.v = x\n  let x: Int = 99\n  return x\nend\n";
        std::fs::write(dir.join("no_clos.sal"), no_closure).expect("write no_clos");
        let lean = Command::new(env!("CARGO_BIN_EXE_sal"))
            .current_dir(&dir)
            .args(["emit", "lean", "--prove=kernel", "-o", "no_clos.lean", "no_clos.sal"])
            .output()
            .expect("emit lean");
        assert!(lean.status.success(), "{}{}", String::from_utf8_lossy(&lean.stdout), String::from_utf8_lossy(&lean.stderr));
        assert!(!std::fs::read_to_string(dir.join("no_clos.lean")).expect("read").contains("sorry"));
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal5_defer_use_after_move_and_dangling_slice_rejections() {
    let rejects = [
        // must record holding Own<Int> read in defer then moved via take
        ("must record W\n  pos: Int\n  b: Own<Int>\nend\nrecord Cell\n  v: Int\nend\nfunction consumeW(take w: W) returns Int effects [alloc]\n  let W(pos: p, b: bx) = take w\n  return p + unbox(bx)\nend\nfunction bug(edit out: Cell) returns Int effects [alloc]\n  var w = W(pos: 10, b: own(99))\n  defer out.v = unbox(w.b)\n  return consumeW(take w)\nend\n", "defer"),
        // Own<Int> unboxed in defer then taken
        ("record Cell\n  v: Int\nend\nfunction dropBox(take b: Own<Int>) returns Int effects [alloc]\n  return unbox(b)\nend\nfunction bug(edit out: Cell) returns Int effects [alloc]\n  var b: Own<Int> = own(99)\n  defer out.v = unbox(b)\n  return dropBox(take b)\nend\n", "defer"),
        // must record field read in defer then moved
        ("must record W\n  pos: Int\nend\nrecord Cell\n  v: Int\nend\nfunction consumeW(take w: W) returns Int\n  let W(pos: p) = take w\n  return p\nend\nfunction bug(edit out: Cell) returns Int\n  var w = W(pos: 42)\n  defer out.v = w.pos\n  return consumeW(take w)\nend\n", "defer"),
        // must record field mutated in defer then moved
        ("must record W\n  pos: Int\nend\nfunction consumeW(take w: W) returns Int\n  let W(pos: p) = take w\n  return p\nend\nfunction bug() returns Int\n  var w = W(pos: 42)\n  defer w.pos = 99\n  return consumeW(take w)\nend\n", "defer"),
        // Own<Int> moved twice (defer + body, and two defers)
        ("function dropBox(take b: Own<Int>) returns Int effects [alloc]\n  return unbox(b)\nend\nfunction bug() returns Int effects [alloc]\n  var b: Own<Int> = own(99)\n  defer let _ = dropBox(take b)\n  return dropBox(take b)\nend\n", "defer"),
        ("function dropBox(take b: Own<Int>) returns Int effects [alloc]\n  return unbox(b)\nend\nfunction bug() returns Int effects [alloc]\n  var b: Own<Int> = own(99)\n  defer let _ = dropBox(take b)\n  defer let _ = dropBox(take b)\n  return 0\nend\n", "defer"),
        // Own<Int> moved inside defer in a loop
        ("function dropBox(take b: Own<Int>) returns Int effects [alloc]\n  return unbox(b)\nend\nfunction bug() returns Int effects [alloc]\n  var b: Own<Int> = own(99)\n  for i in 0..2\n    defer let _ = dropBox(take b)\n  end\n  return dropBox(take b)\nend\n", "inside a loop"),
        // LIFO UAM: defer read w followed by defer take w
        ("must record W\n  pos: Int\nend\nrecord Cell\n  v: Int\nend\nfunction consumeW(take w: W) returns Int\n  let W(pos: p) = take w\n  return p\nend\nfunction bug(edit out: Cell) returns Int\n  var w = W(pos: 7)\n  defer out.v = w.pos\n  defer let _ = consumeW(take w)\n  return 0\nend\n", "defer"),
        // P0 #3: defer listDrop inside branch returning asSlice(xs) & alias ys
        ("function bug() returns Int effects [alloc]\n  var xs: List<Int> = listNew()\n  let _ = listPush(xs, 42)\n  let s = if true\n    defer let _ = listDrop(xs)\n    asSlice(xs)\n  else\n    asSlice(xs)\n  end\n  return sliceGet(s, 0)\nend\n", "mutated or dropped by `defer`"),
        ("function bug() returns Int effects [alloc]\n  var xs: List<Int> = listNew()\n  let _ = listPush(xs, 42)\n  let ys = xs\n  let s = if true\n    defer let _ = listDrop(ys)\n    asSlice(xs)\n  else\n    asSlice(xs)\n  end\n  return sliceGet(s, 0)\nend\n", "mutated or dropped by `defer`"),
        // return asSlice(xs) with defer listDrop(xs)
        ("function bug() returns Slice<Int> effects [alloc]\n  var xs: List<Int> = listNew()\n  let _ = listPush(xs, 1)\n  defer let _ = listDrop(xs)\n  return asSlice(xs)\nend\n", "borrow"),
        // outer view rebound to xs inside block / loop-break with defer listDrop(xs)
        ("function bug() returns Int effects [alloc]\n  var ys: List<Int> = listNew()\n  let _ = listPush(ys, 1)\n  var xs: List<Int> = listNew()\n  let _ = listPush(xs, 2)\n  var s = asSlice(ys)\n  if true\n    defer let _ = listDrop(xs)\n    s = asSlice(xs)\n  end\n  return sliceGet(s, 0)\nend\n", "outer view"),
        ("function bug() returns Int effects [alloc]\n  var ys: List<Int> = listNew()\n  let _ = listPush(ys, 1)\n  var xs: List<Int> = listNew()\n  let _ = listPush(xs, 2)\n  var s = asSlice(ys)\n  for i in 0..2\n    defer let _ = listDrop(xs)\n    s = asSlice(xs)\n    break\n  end\n  return sliceGet(s, 0)\nend\n", "outer view"),
    ];
    for (src, needle) in rejects {
        let m = sal_core::parse_module(src).expect("parse");
        let err = sal_core::check_module(&m).expect_err(&format!("expected check failure for:\n{src}"));
        let msg: String = err.diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n");
        assert!(msg.contains(needle), "expected `{needle}` in diagnostics:\n{msg}\n---\n{src}");
    }

    // P2 #9: return inside Expr::If inside defer -> control flow error, NOT "`try`"; nested defer -> exactly 1 diagnostic.
    let cf = sal_core::parse_module("function bug(c: Bool) returns Int\n  defer let _ = if c\n    return 1\n  else\n    0\n  end\n  return 0\nend\n").unwrap();
    let cf_err = sal_core::check_module(&cf).unwrap_err();
    assert!(cf_err.diagnostics.iter().any(|d| d.message.contains("control flow")), "{:?}", cf_err.diagnostics);
    assert!(!cf_err.diagnostics.iter().any(|d| d.message.contains("`try`")), "{:?}", cf_err.diagnostics);

    let nd = sal_core::parse_module("function foo() returns Int\n  return 0\nend\nfunction bug() returns Int\n  defer defer let _ = foo()\n  return 0\nend\n").unwrap();
    let nd_err = sal_core::check_module(&nd).unwrap_err();
    assert_eq!(nd_err.diagnostics.iter().filter(|d| d.message.contains("nested `defer`")).count(), 1, "{:?}", nd_err.diagnostics);

    // P2 #9: p112_views check_escaping_temp_views visits defer body (emit c rejects temporary view in defer).
    let dir = backend_parity::temp_dir("rt-sal5-views");
    let view_src = "function id(s: Slice<Int>) returns Slice<Int>\n  return s\nend\nfunction bug() returns Int\n  defer let _ = id(asSlice([1, 2, 3]))\n  return 0\nend\n";
    // Escaping via binding inside defer (`let _ = ...` vs `let v = asSlice(...)`): `let v = asSlice([1,2,3])` escapes into local `v`
    let view_src2 = "function bug() returns Int\n  defer let v = asSlice([1, 2, 3])\n  return 0\nend\n";
    let _ = view_src;
    std::fs::write(dir.join("v.sal"), view_src2).expect("write v");
    let c_out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(["emit", "c", "v.sal"]).output().expect("emit c");
    assert!(!c_out.status.success(), "expected temp view inside defer to fail check/emit");

    // Valid LIFO: defer consumeW(take w) BEFORE defer out.v = w.pos (read runs first, take second!).
    let valid_lifo = "must record W\n  pos: Int\nend\nrecord Cell\n  v: Int\nend\nfunction consumeW(take w: W) returns Int\n  let W(pos: p) = take w\n  return p\nend\nfunction okLifoHelper(edit c: Cell) returns Int\n  var w = W(pos: 33)\n  defer let _ = consumeW(take w)\n  defer c.v = w.pos\n  return 0\nend\nfunction okLifo() returns Int\n  var c = Cell(v: 0)\n  let r = okLifoHelper(edit c)\n  return r + c.v\nend\n";
    backend_parity::run_all_backends("rt-sal5-lifo-take", valid_lifo, &[("okLifo", vec![], 33)]);
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal5_interp_branch_value_defer_scope_quantifier_unit_c_and_unit_wrap() {
    let parity_src = r#"
record Cell
  v: Int
end

function branchTailHelper(edit out: Cell) returns Int
  let r = if true
    defer out.v = out.v * 10 + 2
    out.v = out.v * 10 + 1
    out.v
  else
    0
  end
  return r * 100 + out.v
end

function branchValTail() returns Int
  var c = Cell(v: 0)
  return branchTailHelper(edit c)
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

function branchRetTail() returns Int
  var c = Cell(v: 5)
  let r = branchRetHelper(edit c)
  return r * 1000 + c.v
end

function deferScopeHelper(edit out: Cell) returns Int
  let x = 10
  defer out.v = x
  defer let x = 99
  return 0
end

function deferScopeIso() returns Int
  var c = Cell(v: 0)
  let _ = deferScopeHelper(edit c)
  return c.v
end

function quantInDeferHelper(c: Bool) returns Int
  defer if true
    let k = -5
    assert(forall k in 0..3 => k >= 0)
  end
  if c
    return 1
  end
  return 2
end

function quantInDefer() returns Int
  return quantInDeferHelper(true) * 10 + quantInDeferHelper(false)
end

unit Meters: Int

function unitWrapStmt() returns Meters
  let defer: Int = 5
  defer Meters
  return 5 Meters
end

function unitWrapCheck() returns Int
  return (unitWrapStmt() as Int)
end
"#;
    backend_parity::run_backends(
        "rt-sal5-misc",
        parity_src,
        &[
            ("branchValTail", vec![], 112),
            ("branchRetTail", vec![], 5099),
            ("deferScopeIso", vec![], 10),
            ("quantInDefer", vec![], 12),
            ("unitWrapCheck", vec![], 5),
        ],
        false,
    );

    // P1 #7: Unit-typed if/match expression with defer in C11 + all backends.
    let unit_src = "record Cell\n  v: Int\nend\nfunction bump(edit out: Cell) returns Unit\n  out.v = out.v + 1\n  return Unit\nend\nfunction unitBranch(edit out: Cell, c: Bool) returns Int\n  let _u: Unit = if c\n    defer out.v = out.v + 10\n    bump(edit out)\n  else\n    Unit\n  end\n  return out.v\nend\nfunction unitTest() returns Int\n  var c = Cell(v: 0)\n  return unitBranch(edit c, true)\nend\n";
    backend_parity::run_all_backends("rt-sal5-unit-c", unit_src, &[("unitTest", vec![], 11)]);
    let dir = backend_parity::temp_dir("rt-sal5-unit-c-cli");
    std::fs::write(dir.join("unit.sal"), unit_src).expect("write unit.sal");
    let cout = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(["emit", "c", "unit.sal"]).output().expect("emit c");
    assert!(cout.status.success(), "{}{}", String::from_utf8_lossy(&cout.stdout), String::from_utf8_lossy(&cout.stderr));
    let c_path = dir.join("unit.c");
    std::fs::write(&c_path, &cout.stdout).expect("write c");
    let cc = Command::new("cc").args(["-fsyntax-only", c_path.to_str().unwrap()]).output().expect("cc");
    assert!(cc.status.success(), "cc failed:\n{}\n---\n{}", String::from_utf8_lossy(&cc.stderr), String::from_utf8_lossy(&cout.stdout));
    let _ = std::fs::remove_dir_all(dir);
}

/// A dynamic `Fn` local shadowing an `Int` / `Fn` after `defer`, and an outer parameter
/// shadowed inside a branch after that branch's `defer`: each entry returns `99 * 100 + 10`.
const FN_SHADOW_SRC: &str = concat!(
    "record Cell\n  v: Int\nend\nfunction makeFn(k: Int) returns Fn() returns Int\n  return function() returns Int do\n    return k\n  end\nend\n",
    "function fnOverIntH(edit out: Cell) returns Int\n  let f: Int = 10\n  defer out.v = f\n  let f: Fn() returns Int = makeFn(99)\n  return f()\nend\n",
    "function fnOverFnH(edit out: Cell) returns Int\n  let f: Fn() returns Int = makeFn(10)\n  defer out.v = f()\n  let f: Fn() returns Int = makeFn(99)\n  return f()\nend\n",
    "function paramShadowH(edit out: Cell, x: Int) returns Int\n  if true\n    defer out.v = x\n    let x: Int = 99\n    return x\n  end\n  return 0\nend\n",
    "function fnOverInt() returns Int\n  var c = Cell(v: 0)\n  let r = fnOverIntH(edit c)\n  return r * 100 + c.v\nend\n",
    "function fnOverFn() returns Int\n  var c = Cell(v: 0)\n  let r = fnOverFnH(edit c)\n  return r * 100 + c.v\nend\n",
    "function paramShadow() returns Int\n  var c = Cell(v: 0)\n  let r = paramShadowH(edit c, 10)\n  return r * 100 + c.v\nend\n",
    "function applyF(f: Fn(Int) returns Int, x: Int) returns Int\n  return f(x)\nend\n",
    "function closureInDeferH(edit out: Cell) returns Int\n  let base = 6\n  defer out.v = applyF(function(k: Int) returns Int do\n    return k + base\n  end, 4)\n  return 99\nend\n",
    "function closureInDefer() returns Int\n  var c = Cell(v: 0)\n  let r = closureInDeferH(edit c)\n  return r * 100 + c.v\nend\n",
);

#[test]
fn sal5_fn_local_and_outer_param_shadow_after_defer_parity() {
    let cases: Vec<backend_parity::Case> = ["fnOverInt", "fnOverFn", "paramShadow", "closureInDefer"].iter().map(|n| (*n, vec![], 9910)).collect();
    backend_parity::run_all_backends("rt-sal5-fn-shadow", FN_SHADOW_SRC, &cases);
    let dir = backend_parity::temp_dir("rt-sal5-fn-shadow-cli");
    std::fs::write(dir.join("fs.sal"), FN_SHADOW_SRC).expect("write fs.sal");
    let emit = |target: &str| {
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(["emit", target, "fs.sal"]).output().expect("emit");
        assert!(out.status.success(), "emit {target}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let run = |label: &str, cmd: &mut Command, exe: &str| {
        let build = cmd.current_dir(&dir).output().expect(label);
        assert!(build.status.success(), "{label}: {}", String::from_utf8_lossy(&build.stderr));
        let ran = Command::new(dir.join(exe)).output().expect(exe);
        assert!(ran.status.success(), "{label} run: {}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    };
    let c = emit("c") + "\nint main(void) { return !(fnOverInt() == 9910 && fnOverFn() == 9910 && paramShadow() == 9910 && closureInDefer() == 9910); }\n";
    std::fs::write(dir.join("fs.c"), c).expect("write fs.c");
    run("cc", Command::new("cc").args(["-std=c11", "-o", "fs_c", "fs.c"]), "fs_c");
    let rs = emit("rust") + "\nfn main() { assert_eq!((fnOverInt(), fnOverFn(), paramShadow(), closureInDefer()), (9910, 9910, 9910, 9910)); }\n";
    std::fs::write(dir.join("fs.rs"), rs).expect("write fs.rs");
    run("rustc", Command::new("rustc").args(["--edition=2021", "-o", "fs_rs", "fs.rs"]), "fs_rs");
    if Command::new("node").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let js = emit("js") + "\nif (fnOverInt() !== 9910n || fnOverFn() !== 9910n || paramShadow() !== 9910n || closureInDefer() !== 9910n) process.exit(1);\n";
        std::fs::write(dir.join("fs.mjs"), js).expect("write fs.mjs");
        assert!(Command::new("node").current_dir(&dir).arg("fs.mjs").status().expect("node").success(), "JS mismatch");
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn sal5_defer_calling_local_fn_blocks_later_move_or_consume() {
    let make = "function makeFn(k: Int) returns Fn() returns Int\n  return function() returns Int do\n    return k\n  end\nend\nrecord Cell\n  v: Int\nend\n";
    let rejects = [
        // `FnOnce` local consumed by the `defer` and again by the body.
        ("function bug() returns Int\n  let f: FnOnce() returns Int = function() returns Int do\n    return 1\n  end\n  defer let _ = f()\n  return f()\nend\n".to_string(), "already scheduled for consumption by `defer`"),
        // `Fn` local called by the `defer`, then moved away by the body.
        (format!("{make}function consume(take g: Fn() returns Int) returns Int\n  return g()\nend\nfunction bug(edit out: Cell) returns Int\n  let f: Fn() returns Int = makeFn(3)\n  defer out.v = f()\n  return consume(take f)\nend\n"), "while a live `defer` still uses it"),
        // `Fn` local called by the `defer`, then moved into a `FnOnce` parameter.
        (format!("{make}function once(take g: FnOnce() returns Int) returns Int\n  return g()\nend\nfunction bug(edit out: Cell) returns Int\n  let f: Fn() returns Int = makeFn(3)\n  defer out.v = f()\n  return once(take f)\nend\n"), "while a live `defer` still uses it"),
    ];
    for (src, needle) in rejects {
        let m = sal_core::parse_module(&src).expect("parse");
        let err = sal_core::check_module(&m).expect_err(&format!("expected check failure for:\n{src}"));
        let msg: String = err.diagnostics.iter().map(|d| d.message.as_str()).collect::<Vec<_>>().join("\n");
        assert!(msg.contains(needle), "expected `{needle}` in diagnostics:\n{msg}\n---\n{src}");
    }
}

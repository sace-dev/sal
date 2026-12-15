//! SAL 1.1.4 Track C red-team regressions (Neon findings P0-1 .. P1-2).
//!
//! * [`UNBOX_SRC`]: `unbox(take o)` of an `Own<Secret<UInt64>>` scrubs the box (P0-1), and a
//!   fresh secret box is marked right after `sal_rt_own_new`;
//! * [`ARRAY_SET_SRC`]: `arraySet` scrubs the displaced `Own<Secret<T>>` / `Secret<String>`
//!   element (P0-2);
//! * [`BRANCH_SRC`]: the `$br` / `$bv` copies of secret `if` expressions are scrubbed and
//!   survive clang `-O3` / `-Oz` (P0-3);
//! * `makeSecretStr` / `peekStr`: C11 fails closed on runtime-held secrets it never drops (P0-4);
//! * [`PAIR_SRC`]: a `Secret<PlainPair>` result never takes the SSA small-aggregate return (P1-1);
//! * [`BOX_SRC`]: a by-value `read` choice parameter holding a secret is scrubbed by C11 (P1-2).

use super::backend_parity::{Case, checked, run_backends, run_object, temp_dir};
use super::{asm_fn, expected_barriers, ir_fn, run_clang};
use sal_codegen::llvm::find_clang;
use sal_codegen::{LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_object, lower_module_to_mir};
use sal_mir::mir::secret_scrub::drop_scrub;
use sal_mir::mir::{MirFunction, MirModule, MirPlace, MirStmt};
use std::process::Command;

const UNBOX_SRC: &str = "function unboxSecret(x: UInt64) returns Int effects [alloc]
  let o = own(secret<UInt64>(x))
  let k = unbox(take o)
  let _ = k
  return 9
end
";

const ARRAY_SET_SRC: &str = "function arraySetOwnSecret(x: UInt64) returns Int effects [alloc]
  var boxes: Array<Own<Secret<UInt64>>, 2> = [own(secret<UInt64>(x)), own(secret<UInt64>(x + 1))]
  arraySet(edit boxes, 0, own(secret<UInt64>(x + 2)))
  return 10
end
function arraySetStrSecret() returns Int
  var keys: Array<Secret<String>, 2> = [secret(\"k0\"), secret(\"k1\")]
  arraySet(edit keys, 1, secret(\"k2\"))
  return 11
end
";

const BRANCH_SRC: &str = "function branchArr(x: Int, c: Int) returns Int
  let a: Secret<Array<UInt8, 32>> = if c > 0
    secret([x as UInt8; 32])
  else
    secret([1 as UInt8; 32])
  end
  let _ = a
  return 3
end
function branchTail(x: UInt64, c: Int) returns Int
  let a: Secret<UInt64> = if c > 0
    let t = secret<UInt64>(x)
    t
  else
    secret(x + 1)
  end
  let _ = a
  return 5
end
function branchRet(x: UInt64, c: Int) returns Secret<UInt64>
  return if c > 0
    secret(x)
  else
    secret(x + 1)
  end
end
function useBranchRet(x: UInt64, c: Int) returns Int
  let k = branchRet(x, c)
  let _ = k
  return 4
end
";

const PAIR_SRC: &str = "record PlainPair\n  a: Int\n  b: Int\nend
function makePair(x: Int) returns Secret<PlainPair>\n  return secret(PlainPair(a: x, b: x + 1))\nend
function usePair(x: Int) returns Int\n  let p = makePair(x)\n  let _ = p\n  return 6\nend
function makePlain(x: Int) returns PlainPair\n  return PlainPair(a: x, b: x + 1)\nend
function usePlain(x: Int) returns Int\n  let p = makePlain(x)\n  return p.b - p.a\nend
";

const BOX_SRC: &str = "choice KeyBox\n  Empty\n  Full(k: Secret<Array<UInt8, 32>>)\nend
function inspectBox(b: KeyBox) returns Int\n  return match b\n    case KeyBox::Full(k)\n      7\n    case KeyBox::Empty\n      8\n  end\nend
function makeAndInspect(x: Int, full: Int) returns Int\n  var b: KeyBox = KeyBox::Empty\n  if full > 0\n    b = KeyBox::Full(k: secret([x as UInt8; 32]))\n  end
  return inspectBox(b)\nend
";

// @sace-calls drops_in
/// Every `Drop` place in `body` (nested blocks included).
fn drops_in<'m>(body: &'m [MirStmt], out: &mut Vec<&'m MirPlace>) {
    for s in body {
        match s {
            MirStmt::Drop(p) => out.push(p),
            MirStmt::If { then_body, else_body, .. } => {
                drops_in(then_body, out);
                drops_in(else_body, out);
            }
            MirStmt::While { body, .. } | MirStmt::ForRange { body, .. } => drops_in(body, out),
            MirStmt::Match { arms, .. } => arms.iter().for_each(|a| drops_in(&a.body, out)),
            _ => {}
        }
    }
}

// @sace-calls drops_in
// @sace-calls checked
// @sace-calls lower_module_to_mir
/// The `SAL-MIR` of `src` and the scrub steps of the `Drop`s of `$`-prefixed `prefix`
/// temporaries in function `name` (`(local, ops)` as debug text).
fn temp_drops(src: &str, name: &str, prefix: &str) -> Vec<(String, String)> {
    let mir: MirModule = lower_module_to_mir(&checked(src), None).expect("lower");
    let f: &MirFunction = mir.functions.iter().find(|f| f.name == name).expect("function");
    let mut places = Vec::new();
    drops_in(&f.body, &mut places);
    let temps = places.into_iter().filter(|p| p.local.starts_with(prefix));
    temps.map(|p| (p.local.clone(), format!("{:?}", drop_scrub(&mir, &f.name, p).map(|plan| plan.ops)))).collect()
}

/// The `define` line of `name` in LLVM IR text.
fn define_line<'a>(ir: &'a str, name: &str) -> &'a str {
    let heads = [format!("@\"{name}\"("), format!("@{name}(")];
    let found = ir.lines().find(|l| l.starts_with("define") && heads.iter().any(|h| l.contains(h.as_str())));
    found.unwrap_or_else(|| panic!("no `define` of `{name}`:\n{ir}"))
}

// @sace-calls checked
// @sace-calls ir_fn
// @sace-calls run_object
// @sace-calls temp_dir
#[test]
fn unbox_take_scrubs_a_secret_box_before_freeing_it() {
    let module = checked(UNBOX_SRC);
    let jit = compile_module_native(&module).expect("JIT");
    let before = sal_codegen::runtime::sal_rt_live_allocations();
    assert_eq!(jit.call_i64("unboxSecret", &[3]).expect("JIT call"), 9);
    assert_eq!(sal_codegen::runtime::sal_rt_live_allocations(), before, "the consumed box is freed (live=0)");
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    let body = ir_fn(&ir, "unboxSecret");
    let at = |needle: &str| body.match_indices(needle).map(|(i, _)| i).collect::<Vec<_>>();
    let (scrubs, news, sets) = (at("@\"sal_rt_own_scrub\"("), at("@\"sal_rt_own_new\"("), at("@\"sal_rt_own_set_word\"("));
    let (gets, drops) = (at("@\"sal_rt_own_get_word\"("), at("@\"sal_rt_own_drop\"("));
    let (Some(new), Some(set), Some(get), Some(drop)) = (news.first(), sets.first(), gets.first(), drops.first()) else {
        panic!("own / unbox runtime calls in:\n{body}");
    };
    assert!(scrubs.iter().any(|s| new < s && s < set), "a fresh secret box is marked before its words are written:\n{body}");
    assert!(scrubs.iter().any(|s| get < s && s < drop), "`unbox(take o)` scrubs the box before `sal_rt_own_drop`:\n{body}");
    if find_clang().is_some() {
        let dir = temp_dir("secret_unbox");
        let cases: Vec<Case> = vec![("unboxSecret", vec![3], 9)];
        for opt in [LlvmOptLevel::O3, LlvmOptLevel::Oz] {
            let art = compile_module_llvm_object(&module, &LlvmBuildOptions { opt, ..LlvmBuildOptions::default() }).expect("LLVM");
            run_object(&format!("unbox_{opt:?}"), &dir, &art.object_bytes, &cases);
        }
        run_object("unbox_aot", &dir, &compile_module_object(&module).expect("AOT").object_bytes, &cases);
        let _ = std::fs::remove_dir_all(&dir);
    }
}

// @sace-calls temp_drops
// @sace-calls checked
// @sace-calls ir_fn
#[test]
fn array_set_scrubs_the_displaced_secret_element() {
    for (name, symbol) in [("arraySetOwnSecret", "sal_rt_own_scrub"), ("arraySetStrSecret", "sal_rt_secret_scrub_str")] {
        let old = temp_drops(ARRAY_SET_SRC, name, "$old");
        assert!(!old.is_empty() && old.iter().all(|(_, ops)| ops.contains(symbol)), "{name}: the displaced `$old` element runs `{symbol}`: {old:?}");
    }
    let module = checked(ARRAY_SET_SRC);
    let jit = compile_module_native(&module).expect("JIT");
    let before = sal_codegen::runtime::sal_rt_live_allocations();
    assert_eq!(jit.call_i64("arraySetOwnSecret", &[5]).expect("JIT call"), 10);
    assert_eq!(sal_codegen::runtime::sal_rt_live_allocations(), before, "every box is freed (live=0)");
    assert_eq!(jit.call_i64("arraySetStrSecret", &[]).expect("JIT call"), 11);
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&module, None).expect("LLVM IR");
    for (name, symbol) in [("arraySetOwnSecret", "sal_rt_own_scrub"), ("arraySetStrSecret", "sal_rt_secret_scrub_str")] {
        let calls = ir_fn(&ir, name).matches(&format!("call void @\"{symbol}\"(i64")).count();
        assert!(calls >= 3, "{name}: two dying elements plus the displaced one call `{symbol}` ({calls})");
    }
}

// @sace-calls temp_drops
// @sace-calls run_backends
// @sace-calls expected_barriers
// @sace-calls checked
// @sace-calls ir_fn
// @sace-calls asm_fn
// @sace-calls run_clang
// @sace-calls temp_dir
#[test]
fn branch_join_copies_of_secrets_are_scrubbed_under_clang() {
    for (name, prefix) in [("branchArr", "$br"), ("branchTail", "$bv"), ("branchTail", "$br"), ("branchRet", "$br")] {
        let drops = temp_drops(BRANCH_SRC, name, prefix);
        assert!(!drops.is_empty() && drops.iter().all(|(_, ops)| ops.contains("VolatileZero")), "{name}: `{prefix}` is volatile-zeroed: {drops:?}");
    }
    let cases: Vec<Case> = vec![("branchArr", vec![7, 1], 3), ("branchArr", vec![7, 0], 3), ("branchTail", vec![4, 1], 5), ("branchTail", vec![4, 0], 5), ("useBranchRet", vec![2, 1], 4), ("useBranchRet", vec![2, 0], 4)];
    run_backends("secret_branch", BRANCH_SRC, &cases, false);
    let Some(clang) = find_clang() else { return };
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(BRANCH_SRC), None).expect("LLVM IR");
    let expected = expected_barriers(BRANCH_SRC);
    assert!(expected.get("branchArr").is_some_and(|n| *n >= 2), "`a` and `$br` are scrubbed: {expected:?}");
    let dir = temp_dir("secret_branch_dse");
    for opt in ["-O3", "-Oz"] {
        let opt_ir = run_clang(&clang, &dir, &ir, &[opt, "-S", "-emit-llvm"]);
        for (name, want) in expected.iter().filter(|(_, w)| **w > 0) {
            let body = ir_fn(&opt_ir, name);
            let barriers = body.matches("asm sideeffect \"\", \"r,~{memory}\"").count();
            let volatile = body.matches(", i1 true)").count() + body.matches("store volatile").count();
            assert!(barriers >= *want && volatile >= *want, "{opt}: `{name}` lost a scrub ({barriers} barriers, {volatile} volatile, {want} drops):\n{body}");
        }
        let asm = run_clang(&clang, &dir, &ir, &[opt, "-S", "--target=x86_64-unknown-linux-gnu"]);
        let body = asm_fn(&asm, "branchArr");
        assert!(body.matches("#APP").count() >= expected["branchArr"], "{opt}: every `branchArr` scrub keeps its barrier:\n{body}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn c11_fails_closed_on_runtime_held_secrets_it_never_drops() {
    let dir = temp_dir("secret_c11_gate");
    let fixtures = [
        ("make", "function makeSecretStr() returns Secret<String>\n  return secret(\"api-key\")\nend\n"),
        ("peek", "function peekStr(s: Secret<String>) returns Int\n  return 1\nend\n"),
    ];
    for (label, src) in fixtures {
        let path = dir.join(format!("{label}.sal"));
        std::fs::write(&path, src).expect("write sal");
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "c"]).arg(&path).output().expect("sal emit c");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("Secret"), "{label}: `sal emit c` must fail closed:\n{err}\n{}", String::from_utf8_lossy(&out.stdout));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls checked
// @sace-calls ir_fn
// @sace-calls define_line
#[test]
fn secret_aggregate_results_never_take_the_small_ssa_return() {
    let ir = sal_codegen::llvm::emit_module_llvm_ir(&checked(PAIR_SRC), Some(&["usePair", "usePlain"])).expect("LLVM IR");
    let plain = define_line(&ir, "makePlain");
    assert!(plain.contains("internal") && plain.contains("{ i64, i64 }"), "control: a plain pair returns as SSA lanes: {plain}");
    let secret = define_line(&ir, "makePair");
    assert!(secret.contains("internal") && !secret.contains("{ i64, i64 }"), "a `Secret<PlainPair>` result returns through memory: {secret}");
    assert!(!ir_fn(&ir, "makePair").contains("insertvalue"), "no SSA lane staging of the secret pair");
}

// @sace-calls temp_dir
// @sace-calls checked
// @sace-calls run_object
#[test]
fn c11_scrubs_a_by_value_read_choice_holding_a_secret() {
    let module = checked(BOX_SRC);
    let jit = compile_module_native(&module).expect("JIT");
    assert_eq!(jit.call_i64("makeAndInspect", &[3, 1]).expect("JIT"), 7);
    let dir = temp_dir("secret_c11_box");
    std::fs::write(dir.join("b.sal"), BOX_SRC).expect("write sal");
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "c"]).arg(dir.join("b.sal")).output().expect("sal emit c");
    let c = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "sal emit c: {}", String::from_utf8_lossy(&out.stderr));
    let start = c.find(" inspectBox(").and_then(|i| c[i..].find('{').map(|j| i + j)).expect("inspectBox definition");
    let body = &c[start..start + c[start..].find("\n}\n").unwrap_or(c.len() - start)];
    let returns = body.matches("return ").count();
    assert!(returns > 0 && body.matches("sal_volatile_zero((volatile unsigned char *)&").count() >= returns, "the by-value `b` copy is scrubbed before every return:\n{body}");
    std::fs::write(dir.join("b.c"), &c).expect("write c");
    let cc = Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-O2", "-c", "b.c", "-o", "b.o"]).current_dir(&dir).output().expect("cc");
    assert!(cc.status.success(), "cc -std=c11 -Wall -Wextra -Werror:\n{}\n{c}", String::from_utf8_lossy(&cc.stderr));
    let cases: Vec<Case> = vec![("makeAndInspect", vec![3, 1], 7), ("makeAndInspect", vec![3, 0], 8)];
    run_object("c11_box", &dir, &std::fs::read(dir.join("b.o")).expect("read object"), &cases);
    let _ = std::fs::remove_dir_all(&dir);
}

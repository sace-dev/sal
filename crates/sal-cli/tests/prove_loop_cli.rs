//! `sal prove --lean` end to end: per-site goals certify `requires` call sites inside `for`
//! loops by an inductive invariant (base and step kernel-proved) and `--proofs` builds drop
//! exactly those clauses; a broken base case or a step broken on the second iteration
//! certifies nothing and still traps; an exported callee keeps its `requires`; one function
//! the extraction rejects never keeps the rest of the module from being proved; and
//! `%` / bitwise / zero-argument-constant / `u64::MAX` obligations prove in the kernel; and a
//! cast in a loop body certified by the loop invariant loses its runtime check (the same cast
//! with no invariant keeps it and still traps, and a tampered facts file elides nothing).

use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_prove_loop_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// The human `sal prove` row of site `id` (e.g. `counted#s0`).
fn site_row<'a>(out: &'a str, id: &str) -> &'a str {
    out.lines().find(|l| l.split_whitespace().any(|w| w == id)).unwrap_or("")
}

/// Links `obj` with a C driver printing `sym(arg)`; runs it (`None`: no C compiler).
fn run_driver(dir: &Path, obj: &Path, sym: &str, arg: &str) -> Option<ExitStatus> {
    let c = dir.join(format!("{sym}_driver.c"));
    let exe = dir.join(format!("{sym}_driver"));
    let src = format!("#include <stdio.h>\n#include <stdint.h>\nextern int64_t {sym}(int64_t);\nint main(void) {{ printf(\"%lld\\n\", (long long){sym}({arg})); return 0; }}\n");
    std::fs::write(&c, src).expect("write driver");
    Command::new("cc").arg(&c).arg(obj).arg("-o").arg(&exe).output().ok().filter(|o| o.status.success())?;
    Command::new(&exe).output().ok().map(|o| o.status)
}

const LOOPS_SRC: &str = "record Ctr
  next: UInt64
end

function bump(x: UInt64) returns UInt64
  requires x < 0xFFFFFFFFFFFFFFFF
  return x + 1
end

function bumpCtr(c: Ctr) returns Ctr
  requires c.next < 0xFFFFFFFFFFFFFFFF
  return Ctr(next: c.next + 1)
end

function need(x: UInt64) returns UInt64
  requires x >= 1
  return x - 1
end

function atMostOne(x: UInt64) returns UInt64
  requires x <= 1
  return x
end

function counted(n: Int) returns Int
  var x: UInt64 = 0
  var c = Ctr(next: 0)
  for i in 0..n
    x = bump(x)
    c = bumpCtr(c)
  end
  return ((x + c.next) & 255) as Int
end

function baseBroken(n: Int) returns Int
  var x: UInt64 = 0
  var acc: UInt64 = 0
  for i in 0..n
    acc = acc | need(x)
    x = x + 1
  end
  return (acc & 255) as Int
end

function stepBroken(n: Int) returns Int
  var x: UInt64 = 1
  var acc: UInt64 = 0
  for i in 0..n
    acc = acc | atMostOne(x)
    x = x + 1
  end
  return (acc & 255) as Int
end
";

/// Proves `LOOPS_SRC` for `entries` with facts, then builds it with `--proofs`: the prove and
/// build output and the object (`None`: no Lean toolchain or no clang).
fn prove_and_build(dir: &Path, entries: &[&str], tag: &str) -> Option<(String, String, PathBuf)> {
    if !common::lean_available() {
        eprintln!("skipping: no Lean toolchain");
        return None;
    }
    let src = dir.join("loops.sal");
    std::fs::write(&src, LOOPS_SRC).expect("write sal");
    let (facts, obj) = (dir.join(format!("{tag}.facts")), dir.join(format!("{tag}.o")));
    let mut args = vec!["prove", "--solver", "rust", "--lean", "--no-cache"];
    entries.iter().for_each(|e| args.extend(["--entry", e]));
    args.extend(["--emit-facts", facts.to_str().expect("utf8"), src.to_str().expect("utf8")]);
    let proved = common::sal_with_cache_key(dir, &args);
    assert!(facts.is_file(), "{}", common::output_text(&proved));
    let mut args = vec!["build", "--release", "--proofs", facts.to_str().expect("utf8")];
    entries.iter().for_each(|e| args.extend(["--entry", e]));
    args.extend([src.to_str().expect("utf8"), "-o", obj.to_str().expect("utf8")]);
    let built = common::sal_with_cache_key(dir, &args);
    if !built.status.success() && common::output_text(&built).contains("clang") {
        eprintln!("skipping the build: no clang");
        return None;
    }
    assert!(built.status.success(), "{}", common::output_text(&built));
    Some((common::output_text(&proved), common::output_text(&built), obj))
}

#[test]
fn loop_call_sites_certify_by_induction_and_broken_invariants_still_trap() {
    let dir = scratch("induct");
    let Some((proved, built, obj)) = prove_and_build(&dir, &["counted", "baseBroken", "stepBroken"], "l") else { return };
    for site in ["counted#s0", "counted#s1"] {
        assert!(site_row(&proved, site).starts_with("PROVED  kernel"), "{site} is certified by its loop invariant:\n{proved}");
    }
    for site in ["baseBroken#s0", "stepBroken#s0"] {
        assert!(site_row(&proved, site).starts_with("UNKNOWN"), "{site} has no inductive invariant and stays open:\n{proved}");
    }
    let elided = built.lines().find(|l| l.contains("contract checks elided")).unwrap_or("");
    assert!(elided.contains("bump requires 0") && elided.contains("bumpCtr requires 0"), "{built}");
    assert!(!elided.contains("need requires") && !elided.contains("atMostOne requires"), "unproved requires are never elided:\n{built}");
    let cases = [("counted", "1000", true), ("baseBroken", "0", true), ("baseBroken", "1", false), ("stepBroken", "1", true), ("stepBroken", "2", false)];
    for (sym, arg, ok) in cases {
        if let Some(status) = run_driver(&dir, &obj, sym, arg) {
            assert_eq!(status.success(), ok, "{sym}({arg}): {status:?}");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn an_exported_callee_keeps_its_requires() {
    let dir = scratch("export");
    let Some((_, built, obj)) = prove_and_build(&dir, &["counted", "bump"], "e") else { return };
    let elided = built.lines().find(|l| l.contains("contract checks elided")).unwrap_or("");
    assert!(elided.contains("bumpCtr requires 0") && !elided.contains("bump requires 0"), "{built}");
    if let Some(status) = run_driver(&dir, &obj, "bump", "-1LL") {
        assert!(!status.success(), "bump(u64::MAX) must abort on its requires: {status:?}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const ISOLATE_SRC: &str = "record Ctr
  next: UInt64
end

function swapIn(edit a: Ctr, edit b: Ctr)
  ensures a.next == old(b.next) and b.next == old(a.next)
  let t = a.next
  a.next = b.next
  b.next = t
end

function clampSmall(x: Int32) returns Int32
  ensures result <= 999 and result >= -999
  if x > 999
    return 999
  end
  if x < -999
    return -999
  end
  return x
end

function risky(x: Int32) returns Int32
  return x + 1
end
";

#[test]
fn one_unextractable_or_unprovable_function_never_poisons_the_module() {
    if !common::lean_available() {
        eprintln!("skipping: no Lean toolchain");
        return;
    }
    let dir = scratch("isolate");
    let src = dir.join("iso.sal");
    std::fs::write(&src, ISOLATE_SRC).expect("write sal");
    let out = common::output_text(&common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--lean", "--no-cache", src.to_str().expect("utf8")]));
    assert!(site_row(&out, "clampSmall#s0").starts_with("PROVED  kernel"), "{out}");
    assert!(site_row(&out, "risky#s0").starts_with("UNKNOWN"), "{out}");
    assert!(site_row(&out, "swapIn#s0").starts_with("PROVED  kernel"), "{out}");
    let _ = std::fs::remove_dir_all(&dir);
}

const KERNEL_SRC: &str = "record NodeFlags
  bits: UInt64
end

record Ring
  capacity: UInt64
  oldest: UInt64
  next: UInt64
end

function nodeCapacity() returns Int
  return 64
end

function pageSize() returns UInt64
  return 32
end

function flagAt(flags: NodeFlags, at: Int) returns Bool
  requires at >= 0
  requires at < nodeCapacity()
  let shift = at as UInt64
  return ((flags.bits >> (shift & 63)) & 1) == 1
end

function raiseFlag(flags: NodeFlags, at: Int) returns NodeFlags
  requires at >= 0
  requires at < nodeCapacity()
  ensures flagAt(result, at)
  ensures (flags.bits & ~result.bits) == 0
  let shift = at as UInt64
  return NodeFlags(bits: flags.bits | ((1 as UInt64) << (shift & 63)))
end

function ringValid(ring: Ring) returns Bool
  return 0 < ring.capacity and ring.oldest <= ring.next and ring.next - ring.oldest <= ring.capacity
end

function ringSlot(ring: Ring, seq: UInt64) returns UInt64
  requires ringValid(ring)
  requires ring.oldest <= seq and seq < ring.next
  ensures result < ring.capacity and result == seq % ring.capacity
  return seq % ring.capacity
end

function logBound(logged: UInt64, lazy: UInt64) returns Bool
  requires lazy <= 0xFFFFFFFF
  ensures result == (logged > 2 * lazy + pageSize())
  return logged > 2 * lazy + pageSize()
end

function bumpBelowMax(x: UInt64) returns UInt64
  requires x < 0xFFFFFFFFFFFFFFFF
  ensures result > x
  return x + 1
end

law topIsMax(x: UInt64)
  ensures x == 0xFFFFFFFFFFFFFFFF or x + 1 > x
end
";

#[test]
fn modulo_bitwise_constant_and_u64_max_obligations_prove_in_the_kernel() {
    if !common::lean_available() {
        eprintln!("skipping: no Lean toolchain");
        return;
    }
    let dir = scratch("kernel");
    let src = dir.join("k.sal");
    std::fs::write(&src, KERNEL_SRC).expect("write sal");
    let lean = dir.join("k.lean");
    let emitted = common::sal_with_cache_key(&dir, &["emit", "lean", "--prove", "-o", lean.to_str().expect("utf8"), src.to_str().expect("utf8")]);
    let emitted = common::output_text(&emitted);
    assert!(emitted.contains("proved ") && emitted.contains("axioms: "), "{emitted}");
    let axioms = emitted.lines().find_map(|l| l.strip_prefix("axioms: ")).unwrap_or("");
    assert!(axioms.split(", ").all(|a| ["propext", "Classical.choice", "Quot.sound"].contains(&a.trim())), "{emitted}");
    let source = std::fs::read_to_string(&lean).expect("lean written");
    assert!(!source.contains("sorry") && !source.lines().any(|l| l.trim_start().starts_with("axiom ")), "no placeholder, no axiom");
    let out = common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--lean", "--no-cache", src.to_str().expect("utf8")]);
    let out = common::output_text(&out);
    assert!(out.contains(" 0 refuted, 0 unknown"), "every obligation proves:\n{out}");
    for owner in ["raiseFlag", "ringSlot", "logBound", "bumpBelowMax", "topIsMax"] {
        assert!(out.lines().any(|l| l.starts_with("PROVED  kernel") && l.contains(&format!(" {owner}#"))), "{owner}:\n{out}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const BODY_LOOP_SRC: &str = "function bump(x: UInt64) returns UInt64
  requires x < 0xFFFFFFFFFFFFFFFF
  return x + 1
end

function parity(n: Int) returns Int
  var x: UInt64 = 0
  var acc = 0
  for i in 0..n
    x = bump(x)
    acc = acc + ((x as Int) & 1)
  end
  return acc
end

function castBroken(n: Int) returns Int
  var x: UInt64 = 0x7FFFFFFFFFFFFFFF
  var acc = 0
  for i in 0..n
    x = bump(x)
    acc = acc + ((x as Int) & 1)
  end
  return acc
end
";

/// The `sal prove` row of the `kind` site of `owner` (e.g. `parity`, `CastOverflow in body`).
fn kind_row<'a>(out: &'a str, owner: &str, kind: &str) -> &'a str {
    out.lines().find(|l| l.contains(&format!(" {owner}#")) && l.contains(kind)).unwrap_or("")
}

/// `sal emit llvm --entry parity [--proofs facts] src`: the IR and the diagnostics.
fn emit_parity(dir: &Path, src: &Path, facts: Option<&Path>) -> (String, String) {
    let mut args = vec!["emit", "llvm", "--entry", "parity"];
    if let Some(f) = facts {
        args.extend(["--proofs", f.to_str().expect("utf8")]);
    }
    args.push(src.to_str().expect("utf8"));
    let out = common::sal_with_cache_key(dir, &args);
    (String::from_utf8_lossy(&out.stdout).to_string(), String::from_utf8_lossy(&out.stderr).to_string())
}

#[test]
fn loop_body_casts_certify_by_induction_and_lose_their_runtime_check() {
    if !common::lean_available() {
        eprintln!("skipping: no Lean toolchain");
        return;
    }
    let dir = scratch("body");
    let src = dir.join("body.sal");
    std::fs::write(&src, BODY_LOOP_SRC).expect("write sal");
    let (facts, obj) = (dir.join("b.facts"), dir.join("b.o"));
    let (s, f, o) = (src.to_str().expect("utf8"), facts.to_str().expect("utf8"), obj.to_str().expect("utf8"));
    let proved = common::output_text(&common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--lean", "--no-cache", "--entry", "parity", "--entry", "castBroken", "--emit-facts", f, s]));
    assert!(kind_row(&proved, "parity", "CastOverflow in body").starts_with("PROVED  kernel"), "`x <= i` bounds the cast:\n{proved}");
    assert!(kind_row(&proved, "castBroken", "CastOverflow in body").starts_with("UNKNOWN"), "{proved}");
    let ((plain, _), (with, said)) = (emit_parity(&dir, &src, None), emit_parity(&dir, &src, Some(&facts)));
    assert!(plain.contains("@.sal.trap(i32 3)") && !with.contains("@.sal.trap(i32 3)"), "the certified cast check is gone:\n{with}");
    assert!(said.contains("proved body checks elided: ") && said.contains("parity: 1 body check(s)"), "{said}");
    let built = common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", f, "--entry", "parity", "--entry", "castBroken", s, "-o", o]);
    if !built.status.success() && common::output_text(&built).contains("clang") {
        eprintln!("skipping the build: no clang");
        return;
    }
    assert!(built.status.success() && common::output_text(&built).contains("parity: 1 body check(s)"), "{}", common::output_text(&built));
    for (sym, arg, ok) in [("parity", "1000", true), ("castBroken", "0", true), ("castBroken", "1", false)] {
        if let Some(status) = run_driver(&dir, &obj, sym, arg) {
            assert_eq!(status.success(), ok, "{sym}({arg}): {status:?}");
        }
    }
    let forged = std::fs::read_to_string(&facts).expect("facts").replacen("certified", "smt", 1);
    std::fs::write(&facts, forged).expect("tamper");
    let tampered = common::output_text(&common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", f, "--entry", "parity", s, "-o", o]));
    assert!(tampered.contains("proved body checks elided: none (facts signature verification failed)"), "{tampered}");
    let _ = std::fs::remove_dir_all(&dir);
}

// @sace-calls lean_available
// @sace-calls scratch
// @sace-calls sal
// @sace-calls text
// @sace-calls kind_row
// @sace-calls run_driver
#[test]
fn only_inductive_field_equalities_bound_loop_casts() {
    if !common::lean_available() {
        return;
    }
    let dir = scratch("field");
    let src = dir.join("field.sal");
    let (facts, obj) = (dir.join("field.facts"), dir.join("field.o"));
    let (s, f, o) = (src.to_str().expect("src"), facts.to_str().expect("facts"), obj.to_str().expect("obj"));
    let program = "record Cell
  cap: UInt64
end
function make(cap: UInt64) returns Cell
  ensures result.cap == cap
  return Cell(cap: cap)
end
function advance(c: Cell) returns Cell
  ensures result.cap == c.cap
  return Cell(cap: c.cap)
end
function probe(n: Int) returns Int
  var c = make(16)
  var value = 9223372036854775000
  for i in 0..n
    let x: UInt64 = 0x8000000000000000
    let term = ((x % c.cap) as Int) + 2
    let index = i as UInt64
    value = value + (term + ((index - index) as Int))
    c = advance(c)
  end
  return value
end
";
    for changed in [false, true] {
        let source = if changed { program.replace("== c.cap", "== 0x8000000000000001").replace("cap: c.cap", "cap: 0x8000000000000001") } else { program.to_string() };
        std::fs::write(&src, source).expect("write sal");
        let report = common::output_text(&common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--lean", "--no-cache", "--entry", "probe", "--emit-facts", f, s]));
        for kind in ["CastOverflow in body", "AddOverflow in body"] {
            assert!(kind_row(&report, "probe", kind).starts_with(if changed { "UNKNOWN" } else { "PROVED  kernel" }), "{report}");
        }
        if !changed {
            let plain = common::output_text(&common::sal_with_cache_key(&dir, &["emit", "llvm", "--entry", "probe", s]));
            let ir = common::output_text(&common::sal_with_cache_key(&dir, &["emit", "llvm", "--entry", "probe", "--proofs", f, s]));
            assert!(!plain.contains("forfast"), "{plain}");
            assert!(ir.contains("forfast") && ir.contains("forchecked") && ir.contains("with.overflow"), "{ir}");
        }
        let built = common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", f, "--entry", "probe", s, "-o", o]);
        assert!(built.status.success(), "{}", common::output_text(&built));
        for arg in ["1", "2", "9223372036854775807"] {
            if let Some(status) = run_driver(&dir, &obj, "probe", arg) {
                assert_eq!(status.success(), arg == "1" || (!changed && arg == "2"));
            }
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

mod common;

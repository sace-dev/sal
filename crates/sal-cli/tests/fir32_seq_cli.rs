//! `FIR` 3.2 end to end: a bounded byte codec over `Bytes`, a JSON token scanner over `String`
//! and a list builder over `List<Int>` prove in `sal prove` (Z3 alone: `smt1`), in
//! `sal prove --lean` (`kernel`) and in `sal emit lean --prove`; an off-by-one `listGet`, an
//! invalid `bytesSlice`, a false length post-condition and an update lost across a branch are
//! refuted with replayed counterexamples and rejected by the Lean kernel; `sal check` runs no
//! `FIR` / SMT / Lean work.

#![cfg(unix)]

mod backend_parity;

use backend_parity::{lean_available, temp_dir};
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const CODEC: &str = r"
function decodeU16BE(b: Bytes, at: Int) returns Int
 requires at >= 0 and at <= bytesLength(b) - 2
 ensures result >= 0 and result <= 65535
 return (bytesGet(b, at) as Int) * 256 + (bytesGet(b, at + 1) as Int)
end

function frameFits(b: Bytes) returns Bool
 requires bytesLength(b) >= 2
 return decodeU16BE(b, 0) <= bytesLength(b) - 2
end

function framePayload(b: Bytes) returns Bytes effects [alloc]
 requires bytesLength(b) >= 2
 ensures bytesLength(result) <= bytesLength(b) - 2
 let n = (bytesGet(b, 0) as Int) * 256 + (bytesGet(b, 1) as Int)
 if n > bytesLength(b) - 2
   return bytesSlice(b, 2, 2)
 end
 return bytesSlice(b, 2, 2 + n)
end

function encodeHeader(hi: UInt8, lo: UInt8) returns Bytes effects [alloc]
 ensures bytesLength(result) == 2
 ensures bytesGet(result, 0) == hi and bytesGet(result, 1) == lo
 var out = bytesNew()
 bytesPush(out, hi)
 bytesPush(out, lo)
 return out
end

function patchByte(edit b: Bytes, i: Int, v: UInt8) returns Bool effects [alloc]
 requires i >= 0 and i < bytesLength(b)
 ensures bytesLength(b) == old(bytesLength(b))
 ensures bytesGet(b, i) == v
 ensures result
 return bytesSet(b, i, v)
end
";

const JSON: &str = r#"
function tokenAt(s: String, i: Int) returns Int
 requires i >= 0 and i < stringLength(s)
 ensures result >= 0 and result <= 6
 let c = stringByteAt(s, i)
 if c == 123
   return 1
 end
 if c == 125
   return 2
 end
 if c == 91
   return 3
 end
 if c == 93
   return 4
 end
 if c == 58
   return 5
 end
 if c == 44
   return 6
 end
 return 0
end

function structuralCount(s: String) returns Int
 var count = 0
 for i in 0..stringLength(s)
   let c = stringByteAt(s, i)
   let structural = c == 123 or c == 125 or c == 91 or c == 93 or c == 58 or c == 44
   if structural and count < 1000000
     count = count + 1
   end
 end
 return count
end

function keywordKind(s: String) returns Int
 ensures result >= 0 and result <= 3
 ensures not (s == "null") or result == 3
 if s == "true"
   return 1
 end
 if s == "false"
   return 2
 end
 if s == "null"
   return 3
 end
 return 0
end
"#;

const LISTS: &str = r"
function pairList(a: Int, b: Int) returns List<Int> effects [alloc]
 ensures listLength(result) == 2
 ensures listGet(result, 0) == a and listGet(result, 1) == b
 var xs: List<Int> = listNew()
 listPush(xs, a)
 listPush(xs, b)
 return xs
end

function setAt(edit xs: List<Int>, i: Int, v: Int) returns Bool effects [alloc]
 requires i >= 0 and i < listLength(xs)
 ensures listLength(xs) == old(listLength(xs))
 ensures listGet(xs, i) == v
 ensures result
 return listSet(xs, i, v)
end

function appendLen(edit xs: List<Int>, v: Int) returns Int effects [alloc]
 requires listLength(xs) < 1000000
 ensures listLength(xs) == old(listLength(xs)) + 1
 ensures listGet(xs, listLength(xs) - 1) == v
 ensures result == listLength(xs)
 return listPush(xs, v)
end

function iota(n: Int) returns List<Int> effects [alloc]
 requires n >= 0 and n <= 1000
 var xs: List<Int> = listNew()
 for i in 0..n
   listPush(xs, i)
 end
 return xs
end

function pushIf(edit xs: List<Int>, c: Bool, v: Int) returns Int effects [alloc]
 requires listLength(xs) < 1000000
 ensures c or listLength(xs) == old(listLength(xs))
 ensures (not c) or listLength(xs) == old(listLength(xs)) + 1
 if c
   listPush(xs, v)
 end
 return listLength(xs)
end
";

const BUGS: &str = r"
function lastBad(xs: List<Int>) returns Int
 requires listLength(xs) > 0
 return listGet(xs, listLength(xs))
end

function headerBad(b: Bytes) returns Bytes effects [alloc]
 requires bytesLength(b) >= 1
 return bytesSlice(b, 0, 2)
end

function pairBad(a: Int) returns List<Int> effects [alloc]
 ensures listLength(result) == 1
 var xs: List<Int> = listNew()
 listPush(xs, a)
 listPush(xs, a)
 return xs
end

function pushIfBad(edit xs: List<Int>, c: Bool, v: Int) returns Int effects [alloc]
 requires listLength(xs) < 1000000
 ensures listLength(xs) == old(listLength(xs))
 if c
   listPush(xs, v)
 end
 return listLength(xs)
end
";

fn z3_available() -> bool {
    std::env::var_os("SAL_Z3").is_some() || Command::new("z3").arg("-version").output().is_ok_and(|o| o.status.success())
}

fn sal(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("key")).args(args).output().expect("sal");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

fn summary(report: &str) -> &str {
    report.lines().find(|l| l.starts_with("prove: ")).unwrap_or_else(|| panic!("no summary in\n{report}"))
}

fn lean_proves(dir: &Path, file: &str, theorems: usize) {
    let (ok, out) = sal(dir, &["emit", "lean", "--prove", "-o", "out.lean", file]);
    assert!(ok && out.contains(&format!("proved {theorems} theorem(s) with lean")), "{file}\n{out}");
    let axioms = out.lines().find(|l| l.starts_with("axioms:")).unwrap_or_default();
    assert!(!axioms.contains("sorry") && axioms.split([',', ' ', ':']).filter(|a| !a.is_empty()).all(|a| ["axioms", "propext", "Quot.sound", "Classical.choice"].contains(&a)), "{out}");
}

/// `sal prove` (Z3: every non-Tier-0 verdict `smt1`), `sal prove --lean` (every one `kernel`),
/// and `sal emit lean --prove` (`theorems` kernel-checked theorems, standard axioms only).
fn kernel_proves(tag: &str, src: &str, obligations: usize, theorems: usize) {
    if !z3_available() {
        return;
    }
    let dir = temp_dir(&format!("fir32_{tag}"));
    let file = format!("{tag}.sal");
    std::fs::write(dir.join(&file), src).expect("source");
    let (ok, report) = sal(&dir, &["prove", "--no-cache", &file]);
    let all = format!("{obligations} obligations: {obligations} proved");
    assert!(ok && summary(&report).contains(&all) && summary(&report).contains("0 refuted, 0 unknown"), "{report}");
    assert!(summary(&report).contains(" smt1") && !summary(&report).contains("smt2"), "Z3 alone answers sequence goals:\n{report}");
    if lean_available() {
        let (ok, report) = sal(&dir, &["prove", "--no-cache", "--lean", &file]);
        assert!(ok && summary(&report).contains(&format!("{all} ({obligations} kernel)")), "{report}");
        lean_proves(&dir, &file, theorems);
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn byte_codec_proves_in_smt_and_lean() {
    kernel_proves("codec", CODEC, 27, 10);
}

#[test]
fn json_token_scanner_proves_in_smt_and_lean() {
    kernel_proves("json", JSON, 6, 7);
}

#[test]
fn list_builder_proves_in_smt_and_lean() {
    kernel_proves("lists", LISTS, 38, 17);
}

#[test]
fn planted_sequence_bugs_are_refuted_and_rejected() {
    if !z3_available() {
        return;
    }
    let dir = temp_dir("fir32_bugs");
    std::fs::write(dir.join("bugs.sal"), BUGS).expect("source");
    let (ok, report) = sal(&dir, &["prove", "--no-cache", "bugs.sal"]);
    assert!(!ok, "refutations fail `sal prove`:\n{report}");
    let refuted = [
        ("lastBad#", "Runtime in body", "xs = [0]"),
        ("headerBad#", "Runtime in body", "b = [0]"),
        ("pairBad#", "ensures clause 0", "a = 0"),
        ("pushIfBad#", "ensures clause 0", "c = true"),
    ];
    for (site, what, cex) in refuted {
        let at = report.lines().position(|l| l.starts_with("REFUTED") && l.contains(site) && l.contains(what)).unwrap_or_else(|| panic!("{site}\n{report}"));
        let next = report.lines().nth(at + 1).unwrap_or_default();
        assert!(next.contains("counterexample (replayed)") && next.contains(cex), "{site}: {next}\n{report}");
    }
    assert!(summary(&report).contains("4 refuted, 0 unknown"), "{report}");
    if lean_available() {
        let (ok, out) = sal(&dir, &["emit", "lean", "--prove", "-o", "out.lean", "bugs.sal"]);
        assert!(!ok, "the kernel must reject every planted bug\n{out}");
        for theorem in ["lastBad.noFault", "headerBad.noFault", "pairBad.ensures_0_holds", "pushIfBad.ensures_0_holds"] {
            assert!(out.lines().any(|l| l.contains("theorem `") && l.contains(theorem)), "{theorem}\n{out}");
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn check_runs_no_fir_smt_or_lean() {
    let dir = temp_dir("fir32_firewall");
    let fake = dir.join("fake-prover");
    std::fs::write(&fake, format!("#!/bin/sh\ntouch {}\nexit 1\n", dir.join("invoked").display())).expect("fake");
    std::fs::set_permissions(&fake, std::fs::Permissions::from_mode(0o755)).expect("chmod");
    for (name, src) in [("codec.sal", CODEC), ("json.sal", JSON), ("lists.sal", LISTS), ("bugs.sal", BUGS)] {
        std::fs::write(dir.join(name), src).expect("source");
        let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(&dir).args(["check", name])
            .env("SAL_Z3", &fake).env("SAL_BITWUZLA", &fake).env("SAL_LEAN", &fake).env("HOME", &dir).env("PATH", &dir)
            .output().expect("sal");
        assert!(out.status.success(), "{name}: {}", String::from_utf8_lossy(&out.stderr));
        assert!(String::from_utf8_lossy(&out.stdout).contains("verified"), "{name}");
        assert!(!String::from_utf8_lossy(&out.stdout).contains("obligations"), "{name}: check reports no proof obligations");
    }
    assert!(!dir.join("invoked").exists(), "`sal check` must not run a solver or Lean");
    let _ = std::fs::remove_dir_all(dir);
}

/// The Neon 3B-Seq P0 repros (each a false `ensures` that traps or fails at run time): FIR
/// rejects every one, so neither `sal prove` nor `sal prove --lean` certifies anything.
const P0_REPROS: &str = r"
function oldHandle(edit b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures bytesLength(old(b)) == 0
 return bytesPush(b, 7)
end

function mutateCheck(edit a: Bytes, b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures result == 0
 bytesPush(a, 7)
 return bytesLength(b)
end

function sneakyWhile(n: Int) returns Int effects [alloc]
 requires n >= 0 and n <= 100
 ensures result == 0
 var xs: List<Int> = listNew()
 var k = 0
 while listPush(xs, k) <= n
   invariant k >= 0 and k <= n
   decreases n - k
   k = k + 1
 end
 return listLength(xs)
end

function nestedPush() returns Int effects [alloc]
 ensures result == 1
 var xs: List<Int> = listNew()
 listPush(xs, listPush(xs, 42))
 return listLength(xs)
end

function aliasEdit(edit dst: Bytes, edit src: Bytes) returns Int effects [alloc]
 dst = src
 return 0
end

function unsoundAlias() returns Int effects [alloc]
 ensures result == 0
 var a = bytesNew()
 var b = bytesNew()
 aliasEdit(edit a, edit b)
 bytesPush(a, 1)
 return bytesLength(b)
end
";

#[test]
fn neon_p0_sequence_repros_are_never_certified() {
    let dir = temp_dir("fir32_p0");
    std::fs::write(dir.join("p0.sal"), P0_REPROS).expect("source");
    let mut runs = vec![vec!["prove", "--no-cache", "p0.sal"]];
    if lean_available() {
        runs.push(vec!["prove", "--no-cache", "--lean", "p0.sal"]);
    }
    for args in runs {
        let (_, report) = sal(&dir, &args);
        let why = [("oldHandle", "`old(..)`"), ("mutateCheck", "may be shared"), ("sneakyWhile", "loop condition"), ("nestedPush", "earlier operand"), ("unsoundAlias", "may be shared")];
        for (name, reason) in why {
            let skipped = report.lines().any(|l| l.starts_with("SKIPPED") && l.contains(&format!("{name}: FIR")) && l.contains(reason));
            assert!(skipped, "{args:?}: FIR must reject `{name}`\n{report}");
        }
        assert!(summary(&report).contains("0 obligations: 0 proved") && summary(&report).contains("5 skipped"), "{args:?}\n{report}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

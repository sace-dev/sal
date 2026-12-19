//! `sal prove`: the Worth authz kernel proves with nothing refuted (Tier 0, plus the Lean kernel
//! when a toolchain is installed) and a second run is answered from the proof cache in
//! milliseconds; editing a spec helper invalidates exactly its callers; a tampered cache entry
//! is re-verified (fail closed); a broken law fails fast with a shrunk counterexample.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

mod worth_authz_spec;

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some() || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_prove_cli_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// Runs `sal prove --json <args> <src>` with a private cache key; returns the output, the
/// NDJSON lines and the wall time.
fn prove(dir: &Path, src: &Path, args: &[&str]) -> (Output, Vec<String>, Duration) {
    let started = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .arg("prove")
        .arg("--json")
        .args(args)
        .arg(src)
        .env_remove("SAL_CACHE_DIR")
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .output()
        .expect("run sal");
    let elapsed = started.elapsed();
    let lines = String::from_utf8_lossy(&out.stdout).lines().map(str::to_string).collect();
    (out, lines, elapsed)
}

fn summary(lines: &[String]) -> &str {
    lines.iter().find(|l| l.starts_with("{\"summary\":true")).map_or("", String::as_str)
}

/// The NDJSON row of obligation `owner`'s first site of `kind`.
fn row<'a>(lines: &'a [String], owner: &str, kind: &str) -> &'a str {
    let (o, k) = (format!("\"owner\":\"{owner}\""), format!("\"kind\":\"{kind}\""));
    lines.iter().find(|l| l.contains(&o) && l.contains(&k)).map_or("", String::as_str)
}

#[test]
fn worth_authz_proves_and_second_run_comes_from_the_cache() {
    let dir = scratch("authz");
    let src = dir.join("authz_kernel.sal");
    std::fs::write(&src, worth_authz_spec::authz_source()).expect("write sal");
    let lean = lean_available();
    let args: &[&str] = if lean { &["--solver", "rust", "--lean"] } else { &["--solver", "rust"] };
    let (first, lines, _) = prove(&dir, &src, args);
    assert!(first.status.success(), "{}\n{}", lines.join("\n"), String::from_utf8_lossy(&first.stderr));
    let s = summary(&lines);
    assert!(s.contains("\"refuted\":0") && s.contains("\"soundness_errors\":0") && s.contains("\"ok\":true"), "{s}");
    assert!(row(&lines, "holdsBuiltin", "ShiftCount").contains("\"status\":\"proved\""), "{}", lines.join("\n"));
    if lean {
        assert!(row(&lines, "charge", "Ensures").contains("\"trust\":\"kernel\""), "{}", lines.join("\n"));
        assert!(row(&lines, "unionCommutes", "Ensures").contains("\"trust\":\"kernel\""), "{}", lines.join("\n"));
    }
    assert!(dir.join(".sal-cache/proofs/v1").is_dir(), "entries are written next to the source");
    let (second, lines2, wall) = prove(&dir, &src, args);
    assert!(second.status.success());
    let proved: Vec<&String> = lines2.iter().filter(|l| l.contains("\"status\":\"proved\"")).collect();
    assert!(!proved.is_empty() && proved.iter().all(|l| l.contains("\"cached\":true")), "{}", lines2.join("\n"));
    assert_eq!(lines.iter().filter(|l| l.contains("\"status\":\"proved\"")).count(), proved.len(), "the cache answers every proof");
    assert!(wall < Duration::from_secs(2), "cached run took {wall:?}");
    let _ = std::fs::remove_dir_all(&dir);
}

const HELPER_SRC: &str = "function small(v: UInt8) returns Bool\n  return v < 200\nend\n\
law smallBound(x: UInt8)\n  ensures small(x)\nend\n\
function inc(x: UInt8) returns UInt16\n  return (x as UInt16) + 1\nend\n";

#[test]
fn broken_law_fails_fast_and_editing_its_helper_invalidates_it() {
    let dir = scratch("helper");
    let src = dir.join("helper.sal");
    std::fs::write(&src, HELPER_SRC).expect("write sal");
    let (first, lines, wall) = prove(&dir, &src, &["--solver", "rust"]);
    assert!(!first.status.success(), "a refuted law fails the run");
    let law = row(&lines, "smallBound", "Ensures");
    assert!(law.contains("\"status\":\"refuted\"") && law.contains("\"counterexample\":\"x = 200\""), "shrunk to the boundary: {law}");
    assert!(wall < Duration::from_secs(10), "pre-filter took {wall:?}");
    assert!(row(&lines, "inc", "AddOverflow").contains("\"trust\":\"tier0\""));
    let (_, again, _) = prove(&dir, &src, &["--solver", "rust"]);
    assert!(row(&again, "smallBound", "Ensures").contains("\"cached\":true"), "refutations are cached too");
    std::fs::write(&src, HELPER_SRC.replace("v < 200", "v < 255 or v == 255")).expect("edit helper");
    let (fixed, after, _) = prove(&dir, &src, &["--solver", "rust"]);
    let law = row(&after, "smallBound", "Ensures");
    assert!(!law.contains("refuted") && law.contains("\"cached\":false"), "the stale refutation is not reused: {law}");
    assert!(row(&after, "inc", "AddOverflow").contains("\"cached\":true"), "an unrelated function keeps its entry");
    assert!(fixed.status.success(), "{}", after.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn tampered_cache_entries_are_reverified() {
    let dir = scratch("tamper");
    let src = dir.join("helper.sal");
    std::fs::write(&src, HELPER_SRC.replace("v < 200", "v < 255 or v == 255")).expect("write sal");
    let (_, first, _) = prove(&dir, &src, &["--solver", "rust"]);
    let mut tampered = 0;
    let mut stack = vec![dir.join(".sal-cache/proofs/v1")];
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).expect("cache dir").flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if let Ok(text) = std::fs::read_to_string(&p) {
                std::fs::write(&p, text.replace("proved tier0", "proved kernel")).expect("tamper");
                tampered += 1;
            }
        }
    }
    assert!(tampered > 0, "no cache entries were written");
    let (out, lines, _) = prove(&dir, &src, &["--solver", "rust"]);
    assert!(out.status.success());
    let inc = row(&lines, "inc", "AddOverflow");
    assert!(inc.contains("\"trust\":\"tier0\"") && inc.contains("\"cached\":false"), "re-verified, not upgraded: {inc}");
    assert_eq!(row(&first, "inc", "AddOverflow").replace("\"cached\":false", ""), inc.replace("\"cached\":false", ""));
    assert!(summary(&lines).contains("not trusted"), "{}", summary(&lines));
    let (_, healed, _) = prove(&dir, &src, &["--solver", "rust"]);
    assert!(row(&healed, "inc", "AddOverflow").contains("\"cached\":true"), "the re-verified entry is rewritten");
    let _ = std::fs::remove_dir_all(&dir);
}

const ELIDE_SRC: &str = "function clampSmall(x: Int32) returns Int32\n  ensures result <= 999 and result >= -999\n  if x > 999\n    return 999\n  end\n  if x < -999\n    return -999\n  end\n  return x\nend\n";

#[test]
fn emitted_facts_drive_certified_release_elision() {
    if !lean_available() {
        eprintln!("skipping: no Lean toolchain to certify the ensures clause");
        return;
    }
    let dir = scratch("facts");
    let src = dir.join("clamp.sal");
    std::fs::write(&src, ELIDE_SRC).expect("write sal");
    let facts = dir.join("clamp.facts");
    let (out, lines, _) = prove(&dir, &src, &["--solver", "rust", "--lean", "--emit-facts", facts.to_str().expect("utf8 path")]);
    assert!(out.status.success(), "{}", lines.join("\n"));
    let text = std::fs::read_to_string(&facts).expect("facts written");
    assert!(text.starts_with("sal-proved-facts/1\nfn clampSmall ") && text.contains(" certified"), "{text}");
    let build = |facts: &Path| {
        Command::new(env!("CARGO_BIN_EXE_sal"))
            .args(["build", "--release", "--proofs"])
            .arg(facts)
            .arg(&src)
            .arg("-o")
            .arg(dir.join("clamp.o"))
            .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
            .output()
            .expect("run sal build")
    };
    let built = build(&facts);
    let stdout = String::from_utf8_lossy(&built.stdout);
    if !built.status.success() && String::from_utf8_lossy(&built.stderr).contains("clang") {
        eprintln!("skipping the build: no clang");
        return;
    }
    assert!(built.status.success() && stdout.contains("elided: clampSmall ensures 0"), "{stdout}\n{}", String::from_utf8_lossy(&built.stderr));
    std::fs::write(&src, ELIDE_SRC.replace("return 999", "return 1000")).expect("edit");
    let stale = build(&facts);
    let (so, se) = (String::from_utf8_lossy(&stale.stdout), String::from_utf8_lossy(&stale.stderr));
    assert!(stale.status.success() && so.contains("elided: none") && se.contains("hash mismatch"), "stale facts elide nothing:\n{so}\n{se}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn law_entry_keeps_transitive_contracts() {
    let dir = scratch("law-entry");
    let src = dir.join("law.sal");
    std::fs::write(&src, r"
function positive(x: UInt8) returns Bool
  requires x > 0
  ensures result
  return x > 0
end
function helperWithRequires(x: UInt8) returns UInt8
  requires x > 0
  ensures positive(result)
  return x
end
law someLaw(x: UInt8)
  requires x > 0
  let y = helperWithRequires(x)
  ensures y == x
end
").expect("write law");
    let (out, lines, _) = prove(&dir, &src, &["--entry", "someLaw", "--solver", "rust"]);
    assert!(out.status.success(), "{lines:?}\n{}", String::from_utf8_lossy(&out.stderr));
    for name in ["someLaw", "helperWithRequires", "positive"] {
        assert!(!row(&lines, name, "Ensures").is_empty(), "{lines:?}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

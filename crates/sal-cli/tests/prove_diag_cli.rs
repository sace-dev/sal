//! `sal prove` diagnostics point at SAL source: every `UNKNOWN` obligation names its SAL
//! `file:line:col`, the failing clause and the source line, with an actionable hint (human and
//! NDJSON output), and a Lean tactic failure is reported against the SAL clause it proves.

use std::path::PathBuf;
use std::process::Command;

const OVERFLOW: &str = "function addAll(x: Int32, y: Int32) returns Int32\n  requires x < 100\n  ensures result > x\n  return x + y\nend\n";
const LOOP: &str = "function sumTo(n: Int) returns Int\n  var acc = 0\n  for i in 0..n\n    acc = acc + i\n  end\n  return acc\nend\n";
const BUMP: &str = "function bump(x: Int32) returns Int32\n  requires x < 100\n  ensures result > x + 1\n  return x + 1\nend\n";

fn lean_available() -> bool {
    std::env::var_os("SAL_LEAN").is_some() || std::env::var_os("HOME").is_some_and(|h| PathBuf::from(h).join(".elan/bin/lean").exists())
}

/// Runs `sal prove --no-cache <args> case.sal` on `src` in a fresh directory: exit status and
/// the combined output.
fn prove(tag: &str, src: &str, args: &[&str]) -> (bool, String) {
    let dir = std::env::temp_dir().join(format!("sal_prove_diag_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    std::fs::write(dir.join("case.sal"), src).expect("write sal");
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .current_dir(&dir)
        .args(["prove", "--no-cache"])
        .args(args)
        .arg("case.sal")
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key"))
        .output()
        .expect("run sal");
    let _ = std::fs::remove_dir_all(&dir);
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// The `UNKNOWN` line containing `needle` and its indented detail lines.
fn block(out: &str, needle: &str) -> String {
    let mut lines = out.lines().skip_while(|l| !(l.starts_with("UNKNOWN") && l.contains(needle)));
    let head = lines.next().unwrap_or_default();
    std::iter::once(head).chain(lines.take_while(|l| l.starts_with("    "))).collect::<Vec<_>>().join("\n")
}

#[test]
fn tier0_unknowns_name_the_sal_line_clause_and_a_solver_hint() {
    let (ok, out) = prove("tier0", OVERFLOW, &["--solver", "rust"]);
    assert!(ok, "{out}");
    let add = block(&out, "AddOverflow in body");
    assert!(add.contains("\n    at case.sal:4:"), "{out}");
    assert!(add.contains("|   return x + y") || add.contains("| return x + y"), "{out}");
    assert!(add.contains("hint: Tier 0 intervals could not prove this site; re-run with `--solver auto` (Z3/Bitwuzla) or `--lean`"), "{out}");
    let ens = block(&out, "ensures clause 0");
    assert!(ens.contains("\n    at case.sal:3:") && ens.contains("ensures result > x"), "{out}");
    let (_, json) = prove("tier0_json", OVERFLOW, &["--solver", "rust", "--json"]);
    let row = json.lines().find(|l| l.contains("\"kind\":\"AddOverflow\"")).unwrap_or_default();
    assert!(row.contains("\"status\":\"unknown\"") && row.contains("\"cached\":false"), "existing fields stay: {row}");
    assert!(row.contains("\"file\":\"case.sal\",\"line\":4,\"col\":") && row.contains("\"hint\":\"Tier 0 intervals"), "{row}");
}

#[test]
fn loop_unknowns_ask_for_lean() {
    let (ok, out) = prove("loop", LOOP, &["--solver", "rust"]);
    assert!(ok, "{out}");
    let add = block(&out, "AddOverflow in body");
    assert!(add.contains("\n    at case.sal:4:5"), "{out}");
    assert!(add.contains("hint: loop invariants and quantifiers require Lean; re-run with `sal prove --lean`"), "{out}");
}

#[test]
fn lean_tactic_failures_map_back_to_the_sal_clause() {
    if !lean_available() {
        eprintln!("skipping: no Lean toolchain");
        return;
    }
    let (ok, out) = prove("lean", BUMP, &["--solver", "rust", "--lean"]);
    assert!(ok, "{out}");
    let diag: Vec<&str> = out.lines().skip_while(|l| !l.starts_with("LEAN FAILED")).take(3).collect();
    assert!(diag.first().is_some_and(|l| l.starts_with("LEAN FAILED   `bump` ensures clause 0 at case.sal:3:")), "{out}");
    assert!(diag.get(1).is_some_and(|l| l.starts_with("    hint: ")), "{out}");
    assert!(diag.get(2).is_some_and(|l| l.starts_with("    lean: ") && l.contains("ensures_0_holds")), "{out}");
    assert!(!out.contains("LEAN FAILED   `bump` body"), "the provable body is not reported: {out}");
}

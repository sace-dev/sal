//! Red-team #3 end-to-end regressions through the real `sal prove` / `sal build` binaries:
//! exported `requires` checks survive every `--entry` spelling (P0), namespaced contracts are
//! proved (P1-1), traps inside a callee are never blamed on the caller's same-numbered site by
//! the law pre-filter (P1-2) or SMT model replay (P1-3), forged or unsigned facts files elide
//! nothing (P1-4), and `--entry` names the laws it skips (P2-1).

use std::path::{Path, PathBuf};
use std::process::Command;

fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("sal_rt3_{tag}_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    dir
}

/// `true` when `sal prove --solver auto` has an SMT solver to refute with.
fn smt_available() -> bool {
    let on_path = |bin: &str| std::env::var_os("PATH").is_some_and(|p| std::env::split_paths(&p).any(|d| d.join(bin).is_file()));
    std::env::var_os("SAL_Z3").is_some() || std::env::var_os("SAL_BITWUZLA").is_some() || on_path("z3") || on_path("bitwuzla")
}

/// The NDJSON row of `owner`'s first site of `kind`.
fn row<'a>(stdout: &'a str, owner: &str, kind: &str) -> &'a str {
    let (o, k) = (format!("\"owner\":\"{owner}\""), format!("\"kind\":\"{kind}\""));
    stdout.lines().find(|l| l.contains(&o) && l.contains(&k)).unwrap_or("")
}

/// Links `obj` with a C driver calling `sym(5, 1000000)` (or `sym(arg)`), runs it, and returns
/// its exit status (`None`: no C compiler).
fn run_driver(dir: &Path, obj: &Path, sym: &str, call: &str) -> Option<std::process::ExitStatus> {
    let c = dir.join(format!("{sym}_driver.c"));
    let exe = dir.join(format!("{sym}_driver"));
    let src = format!("#include <stdio.h>\n#include <stdint.h>\nextern int64_t {sym}();\nint main(void) {{ printf(\"%lld\\n\", (long long){sym}({call})); return 0; }}\n");
    std::fs::write(&c, src).expect("write driver");
    Command::new("cc").arg(&c).arg(obj).arg("-o").arg(&exe).output().ok().filter(|o| o.status.success())?;
    Command::new(&exe).output().ok().map(|o| o.status)
}

const TOP_SRC: &str = "function sal_ns_withdraw(balance: Int, amount: Int) returns Int\n  requires amount >= 0 and amount <= balance\n  return balance - amount\nend\n";
const NS_SRC: &str = "namespace bank\n  public function withdraw(balance: Int, amount: Int) returns Int\n    requires amount >= 0 and amount <= balance\n    ensures result >= 0\n    return balance - amount\n  end\nend\n";

#[test]
fn p0_mangled_entry_keeps_the_exported_requires_trap() {
    let dir = scratch("p0");
    let cases = [(TOP_SRC, "sal_ns_15sal_ns_withdraw", "sal_ns_15sal_ns_withdraw"), (TOP_SRC, "sal_ns_withdraw", "sal_ns_15sal_ns_withdraw"), (NS_SRC, "sal_ns_4bank8withdraw", "sal_ns_4bank8withdraw"), (NS_SRC, "bank::withdraw", "sal_ns_4bank8withdraw")];
    for (i, (src, entry, sym)) in cases.into_iter().enumerate() {
        let file = dir.join(format!("w{i}.sal"));
        std::fs::write(&file, src).expect("write sal");
        let (facts, obj) = (dir.join(format!("w{i}.facts")), dir.join(format!("w{i}.o")));
        let (file_s, facts_s, obj_s) = (file.to_str().expect("utf8"), facts.to_str().expect("utf8"), obj.to_str().expect("utf8"));
        let proved = common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--no-cache", "--entry", entry, "--emit-facts", facts_s, file_s]);
        assert!(proved.status.success() && facts.is_file(), "{}", common::output_text(&proved));
        let built = common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", facts_s, "--entry", entry, file_s, "-o", obj_s]);
        if !built.status.success() && common::output_text(&built).contains("clang") {
            eprintln!("skipping: no clang");
            return;
        }
        let out = common::output_text(&built);
        assert!(built.status.success() && out.contains("elided: none"), "`--entry {entry}` must not elide the exported requires:\n{out}");
        assert!(out.contains(&format!("exports (C-ABI): {sym}")), "{out}");
        if let Some(status) = run_driver(&dir, &obj, sym, "5, 1000000") {
            assert!(!status.success(), "`--entry {entry}`: {sym}(5, 1000000) must abort, not return -999995 ({status:?})");
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const NS_FALSE_SRC: &str = "namespace bank\n  public function fee(x: Int32) returns Int32\n    ensures result > 100\n    return 0\n  end\nend\n";

#[test]
fn p1_namespaced_contracts_are_proved() {
    let dir = scratch("ns");
    let file = dir.join("fee.sal");
    std::fs::write(&file, NS_FALSE_SRC).expect("write sal");
    let file_s = file.to_str().expect("utf8");
    for entry in [None, Some("bank::fee"), Some("sal_ns_4bank3fee")] {
        let mut args = vec!["prove", "--json", "--no-cache"];
        args.extend(entry.map(|e| ["--entry", e]).into_iter().flatten());
        args.push(file_s);
        let out = common::sal_with_cache_key(&dir, &args);
        let stdout = String::from_utf8_lossy(&out.stdout).to_string();
        let fee = row(&stdout, "bank::fee", "Ensures");
        assert!(!fee.is_empty() && !stdout.contains("__sal_ensures#"), "{entry:?}: the namespaced ensures is an obligation:\n{}", common::output_text(&out));
        if smt_available() {
            assert!(fee.contains("\"status\":\"refuted\"") && !out.status.success(), "{entry:?}: `ensures result > 100` of `return 0` is refuted:\n{}", common::output_text(&out));
        }
    }
    let ok = dir.join("withdraw.sal");
    std::fs::write(&ok, NS_SRC).expect("write sal");
    let out = common::sal_with_cache_key(&dir, &["prove", "--json", "--no-cache", "--entry", "bank::withdraw", ok.to_str().expect("utf8")]);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let ens = row(&stdout, "bank::withdraw", "Ensures");
    assert!(out.status.success() && !ens.is_empty() && !ens.contains("refuted"), "the valid namespaced contract proves cleanly:\n{}", common::output_text(&out));
    let _ = std::fs::remove_dir_all(&dir);
}

const LAW_ATTR_SRC: &str = "function sq(x: Int32) returns Int32\n  return x * x\nend\n\
law sqPositive(x: Int32)\n  requires x > 50000 and x < 2000000000\n  ensures sq(x) > 0 and x + 1 > 0\nend\n";

const REPLAY_ATTR_SRC: &str = "function g(x: Int) returns Int\n  ensures result >= 0\n  return x * x\nend\n\
function f(x: Int) returns Int\n  requires x > 3037000500\n  let r = g(x)\n  return r + 1\nend\n";

#[test]
fn p1_callee_traps_are_not_blamed_on_the_caller() {
    let dir = scratch("attr");
    let law = dir.join("law_attr.sal");
    std::fs::write(&law, LAW_ATTR_SRC).expect("write sal");
    let out = common::sal_with_cache_key(&dir, &["prove", "--json", "--no-cache", "--solver", "rust", law.to_str().expect("utf8")]);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let add = row(&stdout, "sqPositive", "AddOverflow");
    assert!(!add.is_empty() && !add.contains("refuted"), "`sq`'s MulOverflow is not the law's AddOverflow:\n{}", common::output_text(&out));
    assert!(stdout.contains("\"soundness_errors\":0") && !out.status.success(), "no spurious soundness error, the law still fails:\n{}", common::output_text(&out));
    let replay = dir.join("replay_attr.sal");
    std::fs::write(&replay, REPLAY_ATTR_SRC).expect("write sal");
    let out = common::sal_with_cache_key(&dir, &["prove", "--json", "--no-cache", replay.to_str().expect("utf8")]);
    let stdout = String::from_utf8_lossy(&out.stdout).to_string();
    let f_add = row(&stdout, "f", "AddOverflow");
    assert!(!f_add.is_empty() && !f_add.contains("refuted"), "`g#s0`'s trap does not verify `f#s0`:\n{}", common::output_text(&out));
    if smt_available() {
        assert!(row(&stdout, "g", "MulOverflow").contains("\"status\":\"refuted\""), "the real trap is still found:\n{}", common::output_text(&out));
    }
    let _ = std::fs::remove_dir_all(&dir);
}

const CLAMP_SRC: &str = "function clampSmall(x: Int) returns Int\n  ensures result <= 999 and result >= -999\n  if x > 999\n    return 1000\n  end\n  if x < -999\n    return -999\n  end\n  return x\nend\n";

#[test]
fn p1_forged_facts_elide_nothing() {
    let dir = scratch("forge");
    let file = dir.join("clamp.sal");
    std::fs::write(&file, CLAMP_SRC).expect("write sal");
    let (file_s, honest) = (file.to_str().expect("utf8"), dir.join("honest.facts"));
    let proved = common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--no-cache", "--emit-facts", honest.to_str().expect("utf8"), file_s]);
    let text_h = std::fs::read_to_string(&honest).unwrap_or_default();
    assert!(proved.status.success() && text_h.starts_with("sal-proved-facts/1\nfn clampSmall "), "{}", common::output_text(&proved));
    let before_prover = text_h.find("prover ").unwrap_or(text_h.len());
    let forged = [
        ("appended", format!("{text_h}site 0 certified\n")),
        ("inserted", format!("{}site 0 certified\n{}", &text_h[..before_prover], &text_h[before_prover..])),
        ("unsigned", text_h.lines().filter(|l| !l.starts_with("prover ") && !l.starts_with("mac ")).map(|l| format!("{l}\n")).collect::<String>() + "site 0 certified\n"),
        ("hash-bit", text_h.replacen("fn clampSmall 6", "fn clampSmall 7", 1).replacen("fn clampSmall 0", "fn clampSmall 1", 1)),
    ];
    let other_key = scratch("forge_key");
    let foreign = dir.join("foreign.facts");
    let _ = common::sal_with_cache_key(&other_key, &["prove", "--solver", "rust", "--no-cache", "--emit-facts", foreign.to_str().expect("utf8"), file_s]);
    let foreign_text = std::fs::read_to_string(&foreign).unwrap_or_default().replace("prover ", "site 0 certified\nprover ");
    for (tag, body) in forged.into_iter().chain([("foreign-key", foreign_text)]) {
        let (facts, obj) = (dir.join(format!("{tag}.facts")), dir.join(format!("{tag}.o")));
        std::fs::write(&facts, &body).expect("write forged facts");
        let built = common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", facts.to_str().expect("utf8"), file_s, "-o", obj.to_str().expect("utf8")]);
        if !built.status.success() && common::output_text(&built).contains("clang") {
            eprintln!("skipping: no clang");
            return;
        }
        let out = common::output_text(&built);
        assert!(out.contains("elided: none") && out.contains("signature verification"), "{tag}: forged facts must be rejected:\n{out}");
        if let Some(status) = run_driver(&dir, &obj, "clampSmall", "5000") {
            assert!(!status.success(), "{tag}: clampSmall(5000) must abort on its false ensures, not return 1000");
        }
    }
    let ok = common::sal_with_cache_key(&dir, &["build", "--release", "--proofs", honest.to_str().expect("utf8"), file_s, "-o", dir.join("h.o").to_str().expect("utf8")]);
    assert!(!common::output_text(&ok).contains("signature verification"), "honest signed facts verify:\n{}", common::output_text(&ok));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&other_key);
}

#[test]
fn p2_entry_names_the_laws_it_skips() {
    let dir = scratch("laws");
    let file = dir.join("laws.sal");
    std::fs::write(&file, "function f(x: Int32) returns Int32\n  return x\nend\nlaw brokenLaw(x: UInt8)\n  ensures x < 200\nend\n").expect("write sal");
    let out = common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--no-cache", "--entry", "f", file.to_str().expect("utf8")]);
    assert!(common::output_text(&out).contains("skipped 1 law(s) not named by --entry") && common::output_text(&out).contains("brokenLaw"), "{}", common::output_text(&out));
    let all = common::sal_with_cache_key(&dir, &["prove", "--solver", "rust", "--no-cache", file.to_str().expect("utf8")]);
    assert!(!common::output_text(&all).contains("not named by --entry") && !all.status.success(), "without --entry the law is proved (and refuted):\n{}", common::output_text(&all));
    let _ = std::fs::remove_dir_all(&dir);
}

mod common;

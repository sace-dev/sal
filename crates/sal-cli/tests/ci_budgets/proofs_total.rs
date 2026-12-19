//! Batch C2: `sal build --release --proofs` total-function size budget (LLVM).
//!
//! The fixture `proofs_total.sal` has no `requires` and no `effects` clause (all pure). Its
//! one export is `totalKernel(seed, k)`, which mixes `%`-bounded lanes (`+ - * / %`, `>>`) through a
//! non-constant `Array<Int, 8>` window. Every fault site is safe on every input. Tier 0 proves
//! all but one: the correlated `x - x % 7` in `totalLo`, which needs Lean. LLVM cannot drop that
//! one either, so a plain build keeps the trap stub and imports `abort`. With
//! Lean-certified facts every function is total: the object must drop `abort`, shrink as a
//! whole and in `.text` (ELF hosts), and print exactly what the plain build prints.

use super::{elf_sections, path_str, text_bytes};
use sal_codegen::llvm::find_clang;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

/// A C driver that prints `totalKernel` over a 13 x 13 grid of edge and ordinary inputs.
const PARITY_DRIVER: &str = "#include <stdio.h>\n#include <stdint.h>\n\
int64_t totalKernel(int64_t, int64_t);\n\
static const int64_t v[] = {0, 1, -1, 7, -7, 4095, 65536, -65537, 1000003,\n\
  INT64_MAX, INT64_MIN, INT64_MAX - 6, INT64_MIN + 6};\n\
int main(void) {\n\
  const int n = (int)(sizeof v / sizeof v[0]);\n\
  for (int i = 0; i < n; i++)\n\
    for (int j = 0; j < n; j++)\n\
      printf(\"%lld\\n\", (long long)totalKernel(v[i], v[j]));\n\
  return 0;\n\
}\n";

fn total_fixture() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/budget/proofs_total.sal")
}

/// Run `sal <args>` with a per-test `SAL_CACHE_KEY_FILE` (so `prove` and `build` agree on
/// the facts MAC key), asserting success; returns stdout.
fn keyed_sal(dir: &Path, args: &[&str]) -> String {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).args(args).env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).output().expect("run sal");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(out.status.success(), "sal {args:?} failed\n{stdout}\n{}", String::from_utf8_lossy(&out.stderr));
    stdout
}

/// Whether an object still references `abort` (`_abort` on Mach-O, `abort` on ELF).
fn references_abort(object: &[u8]) -> bool {
    object.windows(5).any(|w| w == b"abort")
}

// @sace-calls keyed_sal
/// Build `totalKernel` with `sal build --release <flags>`, link it with [`PARITY_DRIVER`] and run
/// it; returns the object bytes and the driver's stdout.
fn build_and_run(dir: &Path, tag: &str, flags: &[&str]) -> (Vec<u8>, String) {
    let (obj, exe, src) = (dir.join(format!("{tag}.o")), dir.join(tag), total_fixture());
    let mut args = vec!["build", "--release"];
    args.extend_from_slice(flags);
    args.extend(["--entry", "totalKernel", path_str(&src), "-o", path_str(&obj)]);
    keyed_sal(dir, &args);
    let link = Command::new("cc").arg(dir.join("driver.c")).arg(&obj).arg("-o").arg(&exe).output().expect("run cc");
    assert!(link.status.success(), "{tag}: link failed: {}", String::from_utf8_lossy(&link.stderr));
    let run = Command::new(&exe).output().expect("run driver");
    assert!(run.status.success(), "{tag}: driver trapped (status {:?})", run.status);
    (fs::read(&obj).expect("read object"), String::from_utf8_lossy(&run.stdout).into_owned())
}

// @sace-calls keyed_sal
// @sace-calls build_and_run
// @sace-calls references_abort
/// Baseline (2026-12-17, sandbox, `x86_64` Ubuntu, clang 23.1.1, debug `sal`): Lean proves
/// 103/103 sites (3 kernel, 100 tier 0) in about 18.5 s.
/// - `-O3`: `.o` 2752 -> 2552 bytes (-7.3%), `.text` 2033 -> 1957 bytes (-3.7%).
/// - `--size`: `.o` 2000 -> 1824 bytes (-8.8%), `.text.*` 738 -> 713 bytes (-3.4%).
///
/// Every build prints the same 169 lines, all distinct.
#[test]
fn proofs_total_release_drops_abort_and_shrinks() {
    if !super::common::require_lean_toolchain() || find_clang().is_none() || !super::common::cc_available() {
        println!("[budget] proofs_total: SKIP: needs clang, cc and a Lean 4 toolchain (set SAL_CLANG / SAL_LEAN)");
        return;
    }
    let tmp = super::common::TempDir::new("proofs_total");
    let facts = tmp.0.join("total.facts");
    let src = total_fixture();
    let proved = keyed_sal(&tmp.0, &["prove", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", path_str(&facts), path_str(&src)]);
    assert!(proved.contains(", 0 unknown"), "every site must be proved:\n{proved}");
    fs::write(tmp.0.join("driver.c"), PARITY_DRIVER).expect("write driver");
    for (mode, flags) in [("O3", &[][..]), ("Oz", &["--size"][..])] {
        let (plain, plain_out) = build_and_run(&tmp.0, &format!("plain_{mode}"), flags);
        let proofs_flags: Vec<&str> = flags.iter().copied().chain(["--proofs", path_str(&facts)]).collect();
        let (total, total_out) = build_and_run(&tmp.0, &format!("total_{mode}"), &proofs_flags);
        let saved = plain.len().saturating_sub(total.len());
        println!("[budget] proofs_total {mode}: .o {} -> {} bytes (-{saved}, -{}%)", plain.len(), total.len(), saved * 100 / plain.len());
        assert!(references_abort(&plain), "{mode}: the plain build must keep its trap (fixture lost its unfoldable site)");
        assert!(!references_abort(&total), "{mode}: a fully certified object must not import `abort`");
        assert!(total.len() < plain.len(), "{mode}: --proofs object {} bytes >= plain {} bytes", total.len(), plain.len());
        if plain.starts_with(b"\x7fELF") {
            let (before, after) = (text_bytes(&elf_sections(&plain)), text_bytes(&elf_sections(&total)));
            println!("[budget] proofs_total {mode}: .text {before} -> {after} bytes");
            assert!(after > 0 && after < before, "{mode}: --proofs .text {after} bytes, plain {before} bytes");
        }
        assert_eq!(plain_out, total_out, "{mode}: --proofs changed what totalKernel computes");
        let lines: Vec<&str> = plain_out.lines().collect();
        assert_eq!(lines.len(), 169, "{mode}: driver printed {} lines", lines.len());
    }
}

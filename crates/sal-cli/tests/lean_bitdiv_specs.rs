//! Real Lean regressions for packed lanes, balanced division and optional record equality.

use serde_json::Value;
use std::path::Path;
use std::process::Command;

const CODEC: &str = r"
record FourBytes
 b0: UInt8
 b1: UInt8
 b2: UInt8
 b3: UInt8
end
function u32FromLe(b0: UInt8, b1: UInt8, b2: UInt8, b3: UInt8) returns UInt32
 ensures (result & 255) == (b0 as UInt32)
 ensures ((result >> 8) & 255) == (b1 as UInt32)
 ensures ((result >> 16) & 255) == (b2 as UInt32)
 ensures (result >> 24) == (b3 as UInt32)
 return (b0 as UInt32) | ((b1 as UInt32) << 8) | ((b2 as UInt32) << 16) | ((b3 as UInt32) << 24)
end
function u32ToLe(value: UInt32) returns FourBytes
 ensures u32FromLe(result.b0, result.b1, result.b2, result.b3) == value
 return FourBytes(b0: (value & 255) as UInt8, b1: ((value >> 8) & 255) as UInt8, b2: ((value >> 16) & 255) as UInt8, b3: (value >> 24) as UInt8)
end
law bytesRoundTrip(x: UInt32)
 ensures u32FromLe(u32ToLe(x).b0, u32ToLe(x).b1, u32ToLe(x).b2, u32ToLe(x).b3) == x
end
function joinWords(lo: UInt32, hi: UInt32) returns UInt64
 ensures (result & 4294967295) == (lo as UInt64)
 ensures (result >> 32) == (hi as UInt64)
 return (lo as UInt64) | ((hi as UInt64) << 32)
end
law wordsRoundTrip(x: UInt64)
 ensures joinWords((x & 4294967295) as UInt32, (x >> 32) as UInt32) == x
end
";

const HEIGHT: &str = r"
function heightCeiling(len: UInt64) returns UInt32
 ensures result <= 64
 ensures result == 64 or (len >> (result as UInt64)) == 0
 ensures result == 0 or (len >> ((result - 1) as UInt64)) == 1
 return (64 - leadingZeros(len)) as UInt32
end
";

const CHUNKS: &str = r"
function chunkCount(n: UInt64) returns UInt64
 requires n > 0
 ensures result >= 1
 ensures result - 1 == (n - 1) / 32
 ensures n <= 32 or (result >= 2 and (result - 1) * 32 < n)
 ensures n > 32 or result == 1
 if n % 32 == 0
  return n / 32
 end
 return n / 32 + 1
end
function extra(index: UInt64, rem: UInt64) returns UInt64
 if index < rem
  return 1
 end
 return 0
end
function chunkWidth(n: UInt64, chunks: UInt64, index: UInt64) returns UInt64
 requires n > 0
 requires chunks == chunkCount(n)
 requires index < chunks
 ensures result >= 1 and result <= 32
 ensures n < 16 or result >= 16
 return n / chunks + extra(index, n % chunks)
end
function shapeStep(n: UInt64, x: UInt64) returns UInt64
 requires n > 0
 let chunks = chunkCount(n)
 let index = x % chunks
 return chunkWidth(n, chunks, index)
end
function boundedIndex(x: UInt64, chunks: UInt64) returns UInt64
 requires chunks >= 1
 ensures result < chunks
 return x % chunks
end
";

const STAMPS: &str = r"
record Stamp
 hi: UInt64
 lo: UInt64
end
function leftNewer(a: Option<Stamp>, b: Option<Stamp>) returns Bool
 if isNone(a)
  return false
 end
 if isNone(b)
  return true
 end
 let x = unwrapOr(a, Stamp(hi: 0, lo: 0))
 let y = unwrapOr(b, Stamp(hi: 0, lo: 0))
 return x.hi > y.hi or (x.hi == y.hi and x.lo > y.lo)
end
function stampMax(a: Option<Stamp>, b: Option<Stamp>) returns Option<Stamp>
 ensures isNone(a) or isSome(b) or result == a
 ensures isSome(a) or result == b
 ensures isNone(a) or isNone(b) or (result == a and leftNewer(a, b)) or (result == b and not leftNewer(a, b))
 if leftNewer(a, b)
  return a
 end
 return b
end
";

fn check_emit(tag: &str, src: &Path, rejected: &[(&str, usize)]) {
    let lean = src.with_extension("lean");
    let run = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["emit", "lean", "--prove", "-o"])
        .arg(&lean)
        .arg(src)
        .output()
        .expect("emit");
    let report = format!(
        "{}\n{}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(run.status.success(), rejected.is_empty(), "{report}");
    assert!(!report.contains("timeout"), "{report}");
    if rejected.is_empty() {
        assert!(report.contains("(kernel mode)"), "{report}");
        let axioms = report.lines().find_map(|s| s.strip_prefix("axioms: ")).expect("axiom audit");
        for name in axioms.split(", ") {
            assert!(matches!(name, "propext" | "Classical.choice" | "Quot.sound"), "{report}");
        }
        let text = std::fs::read_to_string(lean).expect("emitted Lean");
        // Emit groups fault sites into noFault and the enclosing postconditions.
        let expected: &[&str] = match tag {
            "midpoint" => &[
                "mid0.noFault", "mid1.noFault", "mid2.noFault", "orderMidpoint.noFault",
                "orderMidpoint.ensures_0_holds", "orderMidpoint.ensures_1_holds",
            ],
            "height" => &[
                "heightCeiling.noFault",
                "heightCeiling.ensures_0_holds",
                "heightCeiling.ensures_1_holds",
                "heightCeiling.ensures_2_holds",
            ],
            "chunks" => &["shapeStep.noFault", "boundedIndex.ensures_0_holds"],
            _ => &[],
        };
        for name in expected {
            assert!(text.contains(&format!("theorem «$SalProof».{name} ")), "{name}");
        }
        for banned in ["sorry", "axiom ", "bv_decide", "Lean.ofReduceBool", "Lean.trustCompiler"] {
            assert!(!text.contains(banned), "{banned}");
        }
    } else {
        assert!(report.contains("lean rejected the extraction"), "{report}");
        for &(owner, index) in rejected {
            let name = format!(".{owner}.ensures_{index}_holds");
            // Laws are emitted under their own name, without an ensures suffix.
            let law = format!(".{owner}`");
            assert!(report.contains(&name) || (index == 0 && report.contains(&law)), "{report}");
        }
    }
}

fn check_prove(src: &Path, contracts: &[(&str, usize)], rejected: &[(&str, usize)]) {
    let run = Command::new(env!("CARGO_BIN_EXE_sal"))
        .args(["prove", "--solver", "rust", "--lean", "--no-cache", "--json"])
        .arg(src)
        .output()
        .expect("prove");
    let output = String::from_utf8_lossy(&run.stdout);
    let rows: Vec<Value> = output
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON proof row"))
        .filter(|row: &Value| row.get("obligation").is_some())
        .collect();
    assert!(!rows.is_empty(), "{}", String::from_utf8_lossy(&run.stderr));
    if rejected.is_empty() {
        assert!(run.status.success(), "{output}");
        // Include every fault site, not just the postconditions.
        for row in &rows {
            assert!(row["status"] == "proved" && row["trust"] == "kernel", "{row}");
            assert_eq!(row["cached"], false, "{row}");
        }
    }
    for &(owner, count) in contracts {
        if rejected.is_empty() && matches!(owner, "heightCeiling" | "shapeStep") {
            let sites: Vec<_> = rows.iter().filter(|row| row["owner"] == owner).collect();
            if owner == "heightCeiling" {
                assert_eq!(sites.len(), 8, "{output}");
                assert_eq!(sites.iter().filter(|r| r["kind"] == "ShiftCount").count(), 2);
            } else {
                assert_eq!(sites.len(), 5, "{output}");
                assert_eq!(sites.iter().filter(|r| r["kind"] == "Requires").count(), 4);
                assert!(sites.iter().any(|r| r["kind"] == "RemZero"));
            }
        }
        if owner == "chunkWidth" {
            for kind in ["DivZero", "RemZero", "AddOverflow"] {
                let guarded = rows.iter().any(|row| {
                    row["owner"] == owner && row["kind"] == kind && row["trust"] == "kernel"
                });
                assert!(guarded, "missing kernel proof of {kind}: {output}");
            }
        }
        let post: Vec<_> = rows
            .iter()
            .filter(|row| row["owner"] == owner && row["kind"] == "Ensures")
            .collect();
        assert_eq!(post.len(), count, "{owner}: {output}");
        for (index, row) in post.iter().enumerate() {
            if rejected.contains(&(owner, index)) {
                assert!(row["status"] == "unknown" || row["status"] == "refuted", "{row}");
                assert_ne!(row["trust"], "kernel", "{row}");
            }
        }
    }
}

fn check_case(
    tag: &str,
    source: &str,
    contracts: &[(&str, usize)],
    rejected: &[(&str, usize)],
) {
    let dir = std::env::temp_dir().join(format!("sal-bitdiv-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch");
    let src = dir.join("spec.sal");
    std::fs::write(&src, source).expect("source");
    check_emit(tag, &src, rejected);
    check_prove(&src, contracts, rejected);
    std::fs::remove_dir_all(dir).expect("cleanup");
}

fn check_pair(
    tag: &str,
    source: &str,
    mutation: (&str, &str),
    contracts: &[(&str, usize)],
    rejected: &[(&str, usize)],
) {
    let broken = source.replacen(mutation.0, mutation.1, 1);
    assert_ne!(source, broken);
    check_case(tag, source, contracts, &[]);
    check_case(tag, &broken, contracts, rejected);
}

fn check_height() {
    let contracts = &[("heightCeiling", 3)];
    check_case("height", HEIGHT, contracts, &[]);
    for (from, to, clause) in [
        ("64 - leadingZeros", "63 - leadingZeros", 1),
        ("result <= 64", "result <= 63", 0),
        ("(result - 1) as UInt64", "result as UInt64", 2),
    ] {
        let broken = HEIGHT.replacen(from, to, 1);
        assert_ne!(HEIGHT, broken);
        check_case("height", &broken, contracts, &[("heightCeiling", clause)]);
    }
}

// Independently selectable on short-lived runners, still serial within one process.
static EXTRACTION: std::sync::Mutex<()> = std::sync::Mutex::new(());

#[test]
fn kernel_bridges() {
    if std::env::var_os("SAL_LEAN").is_none() {
        eprintln!("set SAL_LEAN to run Lean 4.36 bridge tests");
        return;
    }
    let _guard = EXTRACTION.lock().expect("Lean lock");
    check_pair(
        "codec",
        CODEC,
        ("<< 8", "<< 7"),
        &[
            ("u32FromLe", 4),
            ("u32ToLe", 1),
            ("bytesRoundTrip", 1),
            ("joinWords", 2),
            ("wordsRoundTrip", 1),
        ],
        &[
            ("u32FromLe", 0),
            ("u32FromLe", 1),
            ("u32ToLe", 0),
            ("bytesRoundTrip", 0),
        ],
    );
}

#[test]
fn kernel_bridges_height() {
    if std::env::var_os("SAL_LEAN").is_none() { return; }
    let _guard = EXTRACTION.lock().expect("Lean lock");
    check_height();
}

#[test]
fn kernel_bridges_chunks() {
    if std::env::var_os("SAL_LEAN").is_none() { return; }
    let _guard = EXTRACTION.lock().expect("Lean lock");
    check_pair(
        "chunks",
        CHUNKS,
        ("result <= 32", "result <= 31"),
        &[("chunkCount", 4), ("chunkWidth", 2), ("shapeStep", 0), ("boundedIndex", 1)],
        &[("chunkWidth", 0)],
    );
}

#[test]
fn kernel_bridges_stamps() {
    if std::env::var_os("SAL_LEAN").is_none() { return; }
    let _guard = EXTRACTION.lock().expect("Lean lock");
    check_pair(
        "stamps",
        STAMPS,
        ("return a\n end\n return b", "return b\n end\n return a"),
        &[("stampMax", 3)],
        &[("stampMax", 0), ("stampMax", 1), ("stampMax", 2)],
    );
}

#[test]
fn kernel_midpoints() {
    if std::env::var_os("SAL_LEAN").is_none() { return; }
    let _guard = EXTRACTION.lock().expect("Lean lock");
    let source = r"
function mid0(a: UInt64, b: UInt64) returns UInt64
 requires a < b
 ensures a <= result and result <= b
 ensures a < b - 1 implies (a < result and result < b)
 return a + (b - a) / 2
end
function mid1(a: UInt64, b: UInt64) returns UInt64
 requires a < b
 ensures a <= result and result <= b
 ensures a < b - 1 implies (a < result and result < b)
 return a + ((b - a) >> 1)
end
function mid2(a: UInt64, b: UInt64) returns UInt64
 requires a < b
 ensures a <= result and result <= b
 ensures a < b - 1 implies (a < result and result < b)
 return (a / 2) + (b / 2) + ((a % 2 + b % 2) / 2)
end
function orderMidpoint(a: UInt64, b: UInt64) returns UInt64
 ensures a < b implies (a <= result and result <= b)
 ensures a < b and a < b - 1 implies (a < result and result < b)
 if a < b
  let gap = b - a
  let half = gap >> 1
  return a + half
 end
 return a
end
";
    check_pair("midpoint", source, ("a <= result", "a < result"),
        &[("mid0", 2), ("mid1", 2), ("mid2", 2), ("orderMidpoint", 2)], &[("mid0", 0)]);
}

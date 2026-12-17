//! `FIR` 3.2 handle aliasing end to end (Neon re-check of Wave 3B-Seq): every repro below is a
//! false `ensures` (or a stale result) over a `Bytes` / `List` handle the runtime shares, so
//! `sal prove` and `sal prove --lean` skip it with the `FIR` reason instead of certifying it,
//! while a pure `read` helper over a two-handle record still kernel-proves.

#![cfg(unix)]

mod backend_parity;

use backend_parity::{lean_available, temp_dir};
use std::path::Path;
use std::process::Command;

/// Stale constructor / array parts (records shared with [`ALIAS_REPROS`]).
const STALE_REPROS: &str = r"
record Pair
  xs: List<Int>
  n: Int
end

choice Both
  Has(xs: List<Int>, n: Int)
  Nothing
end

record BytesPair
  a: Bytes
  b: Bytes
end

function pairLen(p: Pair) returns Int
 return listLength(p.xs)
end

function firstLen(a: Array<Bytes, 2>) returns Int
 return bytesLength(a[0])
end

function mkBytes(n: Int) returns Bytes effects [alloc]
 var out = bytesNew()
 if n > 0
   bytesPush(out, 1)
 end
 return out
end

function staleRecordField() returns Int effects [alloc]
 ensures result == 0
 var xs: List<Int> = listNew()
 return listLength(Pair(xs: xs, n: listPush(xs, 42)).xs)
end

function staleRecordReturn() returns Pair effects [alloc]
 ensures listLength(result.xs) == 0
 var xs: List<Int> = listNew()
 return Pair(xs: xs, n: listPush(xs, 42))
end

function staleVariantReturn() returns Both effects [alloc]
 var xs: List<Int> = listNew()
 return Has(xs: xs, n: listPush(xs, 42))
end

function staleCallRecordArg() returns Int effects [alloc]
 ensures result == 0
 var xs: List<Int> = listNew()
 return pairLen(Pair(xs: xs, n: listPush(xs, 42)))
end

function staleArrayLit() returns Int effects [alloc]
 ensures result == 0
 var b = bytesNew()
 return firstLen([b, mkBytes(bytesPush(b, 1))])
end
";

/// Two handles inside one aggregate, and a `take`n handle a caller copy still reads.
const ALIAS_REPROS: &str = r"
function pushOneByte(edit b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) < 1000
 return bytesPush(b, 1)
end

function mutateSinglePair(edit p: BytesPair) returns Int effects [alloc]
 requires bytesLength(p.a) < 1000 and bytesLength(p.b) == 0
 ensures result == 0
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end

function aliasPairFields(edit p: BytesPair) returns Int effects [alloc]
 p.a = p.b
 return 0
end

function unsoundPairAlias() returns Int effects [alloc]
 ensures result == 0
 var p = BytesPair(a: bytesNew(), b: bytesNew())
 aliasPairFields(edit p)
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end

function makeAliasedPair() returns BytesPair effects [alloc]
 var x = bytesNew()
 return BytesPair(a: x, b: x)
end

function unsoundFreshPair() returns Int effects [alloc]
 ensures result == 0
 var p = makeAliasedPair()
 pushOneByte(edit p.a)
 return bytesLength(p.b)
end

function sneakyTakeMutator(take b: Bytes) returns Int effects [alloc]
 bytesPush(b, 7)
 return 0
end

function callerTakeDirect() returns Int effects [alloc]
 ensures result == 0
 var b = bytesNew()
 let c = b
 sneakyTakeMutator(take b)
 return bytesLength(c)
end

function callerTakeDirectOld(take b: Bytes) returns Int effects [alloc]
 requires bytesLength(b) == 0
 ensures bytesLength(old(b)) == 0
 return sneakyTakeMutator(take b)
end

function sneakyWhileTakeLocal(n: Int) returns Int effects [alloc]
 requires n >= 0 and n <= 100
 ensures result == 0
 var b = bytesNew()
 let c = b
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   k = k + 1
   sneakyTakeMutator(take b)
   return bytesLength(c)
 end
 return bytesLength(c)
end
";

const READ_PAIR: &str = r"
record BytesPair
  a: Bytes
  b: Bytes
end

function readPairLen(p: BytesPair) returns Int
 ensures result == bytesLength(p.a)
 return bytesLength(p.a)
end

function useReadPair() returns Int effects [alloc]
 ensures result == 0
 var p = BytesPair(a: bytesNew(), b: bytesNew())
 return readPairLen(p)
end
";

fn sal(dir: &Path, args: &[&str]) -> (bool, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_sal")).current_dir(dir).env("SAL_CACHE_KEY_FILE", dir.join("key")).args(args).output().expect("sal");
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

#[test]
fn neon_recheck_alias_repros_are_never_certified() {
    let dir = temp_dir("fir32_alias_p0");
    std::fs::write(dir.join("p0.sal"), [STALE_REPROS, ALIAS_REPROS].concat()).expect("source");
    let mut runs = vec![vec!["prove", "--no-cache", "p0.sal"]];
    if lean_available() {
        runs.push(vec!["prove", "--no-cache", "--lean", "p0.sal"]);
    }
    let stale = "earlier operand";
    let why = [
        ("staleRecordField", stale), ("staleRecordReturn", stale), ("staleVariantReturn", stale), ("staleCallRecordArg", stale), ("staleArrayLit", stale),
        ("mutateSinglePair", "may be shared"), ("unsoundPairAlias", "may be shared"), ("unsoundFreshPair", "may be shared"),
        ("callerTakeDirect", "`take`"), ("callerTakeDirectOld", "`take`"), ("sneakyWhileTakeLocal", "`take`"),
    ];
    for args in runs {
        let (_, report) = sal(&dir, &args);
        for (name, reason) in why {
            let skipped = report.lines().any(|l| l.starts_with("SKIPPED") && l.contains(&format!("{name}: FIR")) && l.contains(reason));
            assert!(skipped, "{args:?}: FIR must reject `{name}` ({reason})\n{report}");
            assert!(!report.lines().any(|l| l.starts_with("PROVED") && l.contains(&format!(" {name}#"))), "{args:?}: `{name}` certified\n{report}");
        }
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn read_only_pair_helper_still_kernel_proves() {
    if !lean_available() {
        return;
    }
    let dir = temp_dir("fir32_alias_keep");
    std::fs::write(dir.join("keep.sal"), READ_PAIR).expect("source");
    let (ok, report) = sal(&dir, &["prove", "--no-cache", "--lean", "keep.sal"]);
    let summary = report.lines().find(|l| l.starts_with("prove: ")).unwrap_or_default();
    assert!(ok && summary.contains("2 obligations: 2 proved (2 kernel)"), "{report}");
    assert!(!report.lines().any(|l| l.starts_with("SKIPPED")), "{report}");
    let _ = std::fs::remove_dir_all(dir);
}

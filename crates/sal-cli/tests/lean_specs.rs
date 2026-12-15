//! End-to-end checks through the CLI kernel judge and proof-fact mapping.

use std::process::Command;

fn check(tag: &str, source: &str, valid: bool) {
    if std::env::var_os("SAL_LEAN").is_none() {
        eprintln!("set SAL_LEAN to run Lean 4.36 specification tests");
        return;
    }
    let dir = std::env::temp_dir().join(format!("sal-lean-specs-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch");
    let src = dir.join("spec.sal");
    std::fs::write(&src, source).expect("source");
    let emitted = dir.join("spec.lean");
    let run = Command::new(env!("CARGO_BIN_EXE_sal")).args(["emit", "lean", "--prove", "-o"])
        .arg(&emitted).arg(&src).output().expect("emit");
    let msg = format!("{}\n{}", String::from_utf8_lossy(&run.stdout), String::from_utf8_lossy(&run.stderr));
    assert_eq!(run.status.success(), valid, "{msg}");
    let result = Command::new(env!("CARGO_BIN_EXE_sal")).args(["prove", "--json", "--solver", "rust", "--lean"])
        .env("SAL_CACHE_KEY_FILE", dir.join("cache.key")).arg(&src).output().expect("prove");
    let rows = String::from_utf8_lossy(&result.stdout);
    let post: Vec<_> = rows.lines().filter(|l| l.contains("Ensures")).collect();
    assert!(!post.is_empty(), "{msg}\n{rows}\n{}", String::from_utf8_lossy(&result.stderr));
    if tag == "loops" || tag == "broken" {
        assert_eq!(post.len(), 4, "{rows}");
        for row in rows.lines().filter(|l| l.contains("\"obligation\"") && !l.contains("\"kind\":\"Ensures\"")) {
            assert_eq!(row.contains("\"trust\":\"kernel\""), valid, "{rows}");
        }
    }
    // `holds_loop` is partial correctness: a loop whose broken invariant or rank traps at run
    // time keeps that unproved trap, while its conditional `ensures` holds trivially on fault.
    let trapped = |owner: &str| ["badBase", "badStep", "stalled"].contains(&owner) && tag == "broken";
    for row in post {
        let owner = row.split("\"owner\":\"").nth(1).and_then(|r| r.split('"').next()).unwrap_or_default();
        if !valid && trapped(owner) {
            let trap = format!("\"owner\":\"{owner}\"");
            assert!(rows.lines().any(|l| l.contains(&trap) && l.contains("\"kind\":\"Contract\"") && !l.contains("\"trust\":\"kernel\"")), "{rows}");
            continue;
        }
        assert!(if valid { row.contains("\"trust\":\"kernel\"") } else {
            row.contains("\"status\":\"unknown\"") || row.contains("\"status\":\"refuted\"")
        }, "{msg}\n{rows}");
    }
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn bounded_laws() {
    check("laws", r"
law inRange(n: Int)
  ensures forall i in 0..n => i >= 0 and i < n
end
law witness(n: UInt32)
  requires n > 0
  ensures exists i in 0..n => i == 0
end
law zeros()
  ensures forall i in 0..4 => arrayGet([0, 0, 0, 0], i) == 0
end
", true);
    check("binders", r"
record Edge
  cost: UInt64
end
function allowed(e: Edge, v: UInt64, r: UInt64, res: UInt64, err: UInt64, hreq_0: UInt64,
                 v1: UInt64, w1: UInt64) returns UInt64
  requires e.cost >= v
  requires r == hreq_0 and res == err and v1 == w1
  ensures result == e.cost - v and r == hreq_0
  return e.cost - v
end
", true);
    check("records", r"
record R
 a: Int
 b: Int
end
law same(r: R)
 ensures r == R(a: r.a, b: r.b)
end
law different(r: R, s: R)
 requires r != s
 ensures s != r
end
", true);
    check("cast", r"
law extrema(a: Int, b: Int)
 ensures min(a, b) <= a and min(a, b) <= b and max(a, b) >= a and max(a, b) >= b
end
law byteBounds(b: UInt8)
 ensures (b as Int) >= 0 and (b as Int) <= 255
end
law shortBounds(b: UInt16)
 ensures (b as Int) >= 0 and (b as Int) <= 65535
end
law wordBounds(b: UInt32)
 ensures (b as Int) >= 0 and (b as Int) <= 4294967295
end
law fallback(o: Option<UInt8>)
 ensures (unwrapOr(o, 0) as Int) + 1 <= 256
end
law increment(x: Int)
 requires x < 9223372036854775807
 ensures unwrapOr(Some(x), 0) + 1 > x
end
", true);
}

#[test]
fn false_law() {
    check("false", "law wrong(n: Int)\n ensures forall i in 0..n => i < n - 1\nend\n", false);
    check("unequal", r"
record R
 a: Int
 b: Int
end
law wrong(x: Int)
 ensures R(a: x, b: 1) == R(a: x, b: 2)
end
", false);
}

#[test]
fn total_loops() {
    check("loops", r"
function count(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 while k < n
   invariant 0 <= k and k <= n
   decreases n - k
   k = k + 1
 end
 return k
end
function scan(a: Array<Int, 4>) returns Int
 requires forall i in 0..4 => arrayGet(a, i) == 0
 ensures result == 4
 ensures forall i in 0..result => arrayGet(a, i) == 0
 var k = 0
 while k < 4
   invariant 0 <= k and k <= 4
   invariant forall i in 0..k => arrayGet(a, i) == 0
   decreases 4 - k
   assert(arrayGet(a, k) == 0)
   k = k + 1
 end
 return k
end
function countFor(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 for i in 0..n
   invariant i == k
   k = k + 1
 end
 return k
end
", true);
}

#[test]
fn reject_broken_base_step_rank_and_exit() {
    check("broken", r"
function badBase(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 while k < n
   invariant 0 < k and k <= n
   decreases n - k
   k = k + 1
 end
 return k
end
function badStep(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 while k < n
   invariant 0 == k and k <= n
   decreases n - k
   k = k + 1
 end
 return k
end
function stalled(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 while k < n
   invariant 0 <= k and k <= n
   decreases n
   k = k + 1
 end
 return k
end
function weak(n: Int) returns Int
 requires n >= 0
 ensures result == 5
 var k = 0
 while k < 5
   invariant 0 <= k and k <= 10
   decreases 10 - k
   k = k + 1
 end
 return k
end
", false);
}

//! Total correctness of exiting loops, including every fault and postcondition site.

use std::process::Command;

const GOOD: &str = r"
function scan(s: Slice<Int>) returns Int
 requires sliceLength(s) >= 0
 ensures result >= -1 and result < sliceLength(s)
 for i in 0..sliceLength(s)
   if sliceGet(s, i) < 0
     return i
   end
 end
 return -1
end

function prefixCount(n: Int, limit: Int) returns Int
 requires n >= 0 and limit >= 0
 ensures result <= n and result <= limit
 ensures result == n or result == limit
 ensures forall j in 0..result => j < limit
 var k = 0
 for i in 0..n
   invariant k == i and k <= limit
   invariant forall j in 0..k => j < limit
   if i == limit
     return k
   end
   k = k + 1
 end
 return k
end

function stopAt(n: Int) returns Int
 requires n >= 0
 ensures result == n or result == 5
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   if k == 4
     k = k + 1
     break
   end
   k = k + 1
 end
 return k
end

function whileReturn(n: Int) returns Int
 requires n >= 0
 ensures result == 3 or result == n
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   if k == 3
     return k
   end
   k = k + 1
 end
 return k
end

function forBreak(n: Int) returns Int
 ensures result == 0 or result == 9
 var x = 0
 for i in 0..n
   invariant x == 0
   if i < 2
     continue
   end
   x = 9
   break
 end
 return x
end

function nested(n: Int) returns Int
 ensures result == 3 or result == -1
 for i in 0..n
   if i > 2
     if i < 4
       return i
     end
   end
 end
 return -1
end
";

const BAD: &str = r"
function badEarly(n: Int) returns Int
 ensures result == -1
 for i in 0..n
   if i == 2
     return i
   end
 end
 return -1
end

function badNormal(n: Int) returns Int
 ensures result == 2
 for i in 0..n
   if i == 2
     return i
   end
 end
 return -1
end

function badBreak(n: Int) returns Int
 requires n >= 0
 ensures result == n
 var k = 0
 while k < n
   invariant k >= 0 and k <= n
   decreases n - k
   if k == 2
     break
   end
   k = k + 1
 end
 return k
end

function badValue(s: Slice<Int>) returns Int
 ensures result == result
 for i in 0..sliceLength(s)
   if i == 0
     return sliceGet(s, i + 1)
   end
 end
 return -1
end

function stalled(n: Int) returns Int
 requires n >= 0
 ensures result == 0
 var k = 0
 while k < n
   invariant k == 0
   decreases n - k
   if n == 1
     break
   end
   k = 0
 end
 return k
end

function postFault(n: Int) returns Int
 ensures result == 10
 var d = 1
 for i in 0..n
   invariant d == 1
   if i == 2
     d = 0
     break
   end
 end
 return 10 / d
end

function havoc(n: Int) returns Int
 ensures result == 0
 var x = 0
 for i in 0..n
   if i == 1
     x = 9
     break
   end
 end
 return x
end
";

fn check(tag: &str, source: &str, count: usize, valid: bool) {
    if std::env::var_os("SAL_LEAN").is_none() {
        return;
    }
    let dir = std::env::temp_dir().join(format!("sal-exit-{}-{tag}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("scratch");
    std::fs::write(dir.join("loops.sal"), source).expect("source");
    let sal = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_sal"));
        cmd.current_dir(&dir).env("SAL_CACHE_KEY_FILE", dir.join("cache.key"));
        cmd
    };
    if valid {
        let out = sal().args(["emit", "lean", "--prove", "-o", "loops.lean", "loops.sal"]).output().expect("emit");
        assert!(out.status.success(), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    }
    let out = sal().args(["prove", "--json", "--solver", "rust", "--lean", "--no-cache", "--emit-facts", "facts", "loops.sal"])
        .output().expect("prove");
    let report = String::from_utf8_lossy(&out.stdout);
    let rows: Vec<_> = report.lines().filter(|l| l.contains("\"obligation\"")).collect();
    assert_eq!(rows.iter().filter(|l| l.contains("Ensures")).count(), count, "{report}\n{}", String::from_utf8_lossy(&out.stderr));
    assert_eq!(rows.len(), if valid { 22 } else { 19 }, "{report}");
    assert!(rows.iter().any(|l| l.contains("SliceBounds")), "{report}");
    for row in &rows {
        assert_eq!(row.contains("\"trust\":\"kernel\""), valid, "{report}");
        if valid {
            assert!(row.contains("\"status\":\"proved\"") && row.contains("\"cached\":false"), "{report}");
        } else {
            assert!(row.contains("\"status\":\"unknown\"") || row.contains("\"status\":\"refuted\""), "{report}");
        }
    }
    let facts = std::fs::read_to_string(dir.join("facts")).expect("facts");
    assert_eq!(facts.matches(" certified").count(), if valid { rows.len() } else { 0 }, "{facts}");
    eprintln!("{tag}: {} sites", rows.len());
    let _ = std::fs::remove_dir_all(dir);
}

#[test]
fn all_exits_are_kernel_checked() {
    check("good", GOOD, 8, true);
}

#[test]
fn broken_paths_cannot_certify_any_site() {
    check("bad", BAD, 7, false);
}

mod backend_parity;

use std::fs;
use std::process::Command;

fn run_specs(tag: &str, src: &str, pass: bool) -> String {
    let dir = std::env::temp_dir().join(format!("sal-spec-{tag}-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("temp");
    let path = dir.join("spec.sal");
    fs::write(&path, src).expect("source");
    let out = Command::new(env!("CARGO_BIN_EXE_sal"))
        .arg("test")
        .arg(path)
        .output()
        .expect("sal test");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    fs::remove_dir_all(dir).expect("cleanup");
    assert_eq!(out.status.success(), pass, "{text}");
    text
}

#[test]
fn nested_bounded_law() {
    let out = run_specs(
        "nested",
        r"
law placed(n: UInt8)
  ensures forall i in 0..n => exists j in i..n => i == j
end
",
        true,
    );
    assert!(out.contains("placed"), "{out}");
}

#[test]
fn counterexample_shrinks() {
    let out = run_specs(
        "broken",
        r"
law broken(a: UInt16)
  ensures forall i in 0..a => i < 99
end
",
        false,
    );
    assert!(out.contains("shrunk") && out.contains("a = 100"), "{out}");
}

#[test]
fn loop_heads_and_short_circuit() {
    run_specs(
        "valid",
        r#"
function count(n: Int) returns Int
  requires forall i in 0..n => i < n
  ensures exists i in 0..n => i + 1 == result
  var k = 0
  while k < n
    invariant k >= 0
    invariant k <= n
    decreases n - k
    k = k + 1
  end
  for j in 0..n
    invariant j >= 0
    k = k + 0
  end
  return k
end
test "bounded"
  var i = 2
  while i >= 0
    decreases i
    i = i - 1
  end
  assertEq(i, -1)
  assertEq(count(4), 4)
  assert(forall i in 1..0 => false)
  assert(not (exists i in 0..0 => true))
  assert(exists i in 0..2 => 1 / (1 - i) == 1)
end
"#,
        true,
    );
}

#[test]
fn catches_final_violation_and_stalled_measure() {
    for (tag, clause) in [
        ("exit", "invariant k < 2"),
        ("stall", "decreases 1"),
        ("negative", "decreases -1"),
    ] {
        let out = run_specs(
            tag,
            &format!(
                "test \"bad\"\n  var k = 0\n  while k < 2\n    {clause}\n    k = k + 1\n    continue\n  end\nend\n"
            ),
            false,
        );
        assert!(out.contains("FAIL test") && out.contains("trap"), "{out}");
    }
    for (tag, header) in [("empty", "5..0\n invariant false"), ("final", "0..2\n invariant i < 2")] {
        let src = format!("test \"range\"\n for i in {header}\n continue\n end\nend");
        let out = run_specs(tag, &src, false);
        assert!(out.contains("FAIL test") && out.contains("trap"), "{out}");
    }
}

#[test]
fn executable_backend_parity() {
    let src = r"
function countdown(n: Int) returns Int
  var i = n
  while i >= 0
    decreases i
    i = i - 1
  end
  return i
end
function boundedCount(n: Int) returns Int
  requires forall i in 0..n => i < n
  ensures exists i in 0..n => i + 1 == result
  var k = 0
  while k < n
    invariant forall j in 0..k => j < n
    invariant k <= n
    decreases n - k
    k = k + 1
  end
  return k
end
";
    backend_parity::run_backends("bounded", src, &[("boundedCount", vec![4], 4), ("countdown", vec![3], -1)], false);
}

#[test]
fn short_circuit_counterexample_skips_fault() {
    run_specs("counter", r#"
test "first"
  assert(not (forall k in 0..2 => 1 / (1 - k) == 0))
end
"#, true);
}

#[test]
fn wide_law_stops_within_two_seconds() {
    let path = std::env::temp_dir().join(format!("sal-big-range-{}.sal", std::process::id()));
    fs::write(&path, "law bigRange(n: UInt64)\n ensures forall i in 0..n => i < n\nend\n").expect("law");
    let start = std::time::Instant::now();
    let mut child = Command::new(env!("CARGO_BIN_EXE_sal"))
        .arg("test").arg(&path).stdout(std::process::Stdio::piped()).spawn().expect("sal test");
    while child.try_wait().expect("status").is_none() {
        if start.elapsed() >= std::time::Duration::from_secs(2) {
            let _ = child.kill();
            break;
        }
        std::thread::sleep(std::time::Duration::from_millis(5));
    }
    let result = child.wait_with_output().expect("reap");
    let elapsed = start.elapsed();
    fs::remove_file(path).expect("cleanup");
    let text = String::from_utf8_lossy(&result.stdout);
    assert!(elapsed < std::time::Duration::from_secs(2), "{elapsed:?}");
    assert!(result.status.success() && text.contains("SKIP law   bigRange") && text.contains("budget"), "{text}");
}

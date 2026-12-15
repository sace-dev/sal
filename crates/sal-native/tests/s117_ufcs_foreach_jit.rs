//! SAL 1.1.7 Step 1 — End-to-end JIT execution & zero-leak tests for same-file UFCS and `for item in collection`.

use sal_core::{check_module, parse_module};
use sal_native::jit::compile_module_native;
use sal_native::runtime::sal_rt_live_allocations;

const PROGRAM: &str = r##"
namespace stdlib.json
  public record Document
    score: Int
  end
  public function createDocument() returns Document
    return Document(score: 0)
  end
end
use stdlib::json as json
record Counter
  total: Int
end
private function addTo(edit counter: Counter, delta: Int)
  counter.total = counter.total + delta
end
private function setField(edit doc: json::Document, key: String, val: String) effects [alloc]
  let joined = $"{key}={val}"
  doc.score = doc.score + joined.length()
end
function testInlineArrayForEach() returns Int
  var total = 0
  for target in ["#comments", "#imports", "#declarations"]
    total = total + target.length()
  end
  return total
end
function makeNums() returns List<Int> effects [alloc]
  var xs: List<Int> = listNew()
  let _ = xs.push(10)
  let _ = xs.push(20)
  let _ = xs.push(30)
  return xs
end
function testListForEachBreakContinue() returns Int effects [alloc]
  var xs: List<Int> = listNew()
  let _ = xs.push(5)
  let _ = xs.push(10)
  let _ = xs.push(15)
  let _ = xs.push(20)
  var sum = 0
  for n in xs
    if n == 10
      continue
    end
    if n == 20
      break
    end
    sum = sum + n
  end
  for m in makeNums()
    if m == 30
      break
    end
    sum = sum + m
  end
  return sum
end
function testSliceForEachAndUfcs() returns Int effects [alloc]
  var counter = Counter(total: 1)
  counter.addTo(4)
  var doc = json::createDocument()
  for name in ["a", "bb", "ccc"]
    doc.setField(name, "v")
  end
  let arr = [2, 4, 6, 8]
  let view = arr.asSlice()
  var acc = 0
  for x in view
    acc = acc + x
  end
  return counter.total + doc.score + acc
end
"##;

#[test]
fn jit_executes_same_file_ufcs_and_for_each_with_zero_leaks() {
    let module = parse_module(PROGRAM).expect("parse");
    check_module(&module).expect("check");
    let compiled = compile_module_native(&module).expect("JIT compile");

    let before = sal_rt_live_allocations();
    assert_eq!(compiled.call_i64("testInlineArrayForEach", &[]).expect("array"), 30);
    assert_eq!(sal_rt_live_allocations(), before, "testInlineArrayForEach leaked allocations");

    let before = sal_rt_live_allocations();
    assert_eq!(compiled.call_i64("testListForEachBreakContinue", &[]).expect("list"), 50);
    assert_eq!(sal_rt_live_allocations(), before, "testListForEachBreakContinue leaked allocations");

    let before = sal_rt_live_allocations();
    assert_eq!(compiled.call_i64("testSliceForEachAndUfcs", &[]).expect("slice+ufcs"), 37);
    assert_eq!(sal_rt_live_allocations(), before, "testSliceForEachAndUfcs leaked allocations");
}

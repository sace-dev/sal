//! SAL 1.1.7 Step 1 — `for item in collection` over Array, List, and Slice checker tests.

mod common;

use sal_core::{check_module, parse_module, pretty_print_module};

#[test]
fn for_each_supports_array_list_slice_and_roundtrips() {
    let valid = r##"
function pureArrayLoop() returns Int
  var total = 0
  for target in ["#comments", "#imports", "#declarations"]
    total = total + target.length()
  end
  let fixed = [10, 20, 30]
  for n in fixed
    if n == 20
      continue
    end
    total = total + n
  end
  return total
end

function listAndSliceLoop() returns Int effects [alloc]
  var items: List<Int> = listNew()
  let _ = items.push(1)
  let _ = items.push(2)
  let _ = items.push(3)
  var acc = 0
  for item in items
    if item == 3
      break
    end
    acc = acc + item
  end
  let view = items.asSlice()
  for elem in view
    acc = acc + elem
  end
  return acc
end
"##;
    let module = parse_module(valid).expect("parse for-each");
    check_module(&module).expect("check for-each");
    let printed = pretty_print_module(&module);
    assert!(printed.contains("for target in [\"#comments\", \"#imports\", \"#declarations\"]"), "{printed}");
    assert!(printed.contains("for item in items"), "{printed}");
    assert!(printed.contains("for elem in view"), "{printed}");
    let reparsed = parse_module(&printed).expect("reparse for-each");
    assert_eq!(pretty_print_module(&reparsed), printed);
}

#[test]
fn for_each_rejects_invalid_types_mutating_iterated_list_and_secret_leaks() {
    common::check_err(
        "function bad() returns Int\n  for x in 42\n    return x\n  end\n  return 0\nend\n",
        "cannot iterate over `Int` with `for ... in`; expected a range `a..b`, Array, List, or Slice",
    );
    common::check_err(
        "function badStr() returns Int\n  for ch in \"abc\"\n    return 1\n  end\n  return 0\nend\n",
        "cannot iterate over `String` with `for ... in`; expected a range `a..b`, Array, List, or Slice",
    );
    common::check_err(
        "function badMut()\n  for x in [1, 2, 3]\n    x = 9\n  end\nend\n",
        "immutable",
    );
    common::check_err(
        "function badListMut() effects [alloc]\n  var items: List<Int> = listNew()\n  let _ = items.push(1)\n  for item in items\n    let _ = items.push(item)\n  end\nend\n",
        "while a `for` loop iterates over it",
    );
    common::check_err(
        "function badSecretLeak(keys: Array<Secret<Int>, 2>) returns Int\n  let f = function() returns Int do\n    for k in keys\n      return exposeSecret(k)\n    end\n    return 0\n  end\n  return f()\nend\n",
        "secret",
    );
}

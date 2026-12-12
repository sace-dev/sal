//! The reference interpreter's `[value; count]`: one evaluation, `count` copies, and the
//! `arraySet` copy-out read of the edited array (`arrayGet(s.counts, i) + 1`).

use sal_burnin::sal_interp::{EvalOutcome, EvalValue, eval_sal_source};

fn int(src: &str) -> i64 {
    match eval_sal_source(src, "entry", 100_000).unwrap_or_else(|e| panic!("{e}\n{src}")) {
        EvalOutcome::Value(EvalValue::Int(v)) => v,
        other => panic!("expected Int, got {other:?}\n{src}"),
    }
}

#[test]
fn repeated_literal_evaluates_once_and_copies() {
    let once = "function tick(edit c: Int) returns Int\n  c = c + 1\n  return c * 10\nend\n\
function entry() returns Int\n  var c = 5\n  let xs = [tick(edit c); 4]\n  return c * 1000 + arrayGet(xs, 0) + arrayGet(xs, 3)\nend\n";
    assert_eq!(int(once), 6120);
    let zeros = "function entry() returns Int\n  var xs = [0; 128]\n  arraySet(edit xs, 127, 9)\n  var t = 0\n  for i in 0..128\n    t = t + arrayGet(xs, i)\n  end\n  return t * 1000 + arrayGet(xs, 0)\nend\n";
    assert_eq!(int(zeros), 9000);
    let nested = "function entry() returns Int\n  var g = [[3; 3]; 2]\n  var row = arrayGet(g, 1)\n  arraySet(edit row, 2, 7)\n  arraySet(edit g, 1, row)\n  return arrayGet(arrayGet(g, 0), 2) * 100 + arrayGet(arrayGet(g, 1), 2)\nend\n";
    assert_eq!(int(nested), 307);
}

#[test]
fn array_set_reads_the_edited_field_before_the_store() {
    let src = "record S\n  counts: Array<Int, 8>\nend\n\
function bump(edit s: S, i: Int)\n  requires i >= 0 and i < 8\n  arraySet(edit s.counts, i, arrayGet(s.counts, i) + 1)\nend\n\
function entry() returns Int\n  var s = S(counts: [0; 8])\n  for k in 0..20\n    bump(edit s, k % 3)\n  end\n  return arrayGet(s.counts, 0) * 100 + arrayGet(s.counts, 2) * 10 + arrayGet(s.counts, 7)\nend\n";
    assert_eq!(int(src), 7 * 100 + 6 * 10);
}

#[test]
fn projected_stores_and_temporary_views() {
    let src = "record Pages\n  rows: Array<Array<Int, 2>, 2>\nend\nfunction nestedPut() returns Int\n  var p = Pages(rows: [[1, 2], [3, 4]])\n  var a = [[5, 6], [7, 8]]\n  var b = [p, p]\n  let i: UInt32 = 1\n  arraySet(edit a[i], 0, 9)\n  arraySet(edit p.rows[i], 0, arrayGet(arrayGet(p.rows, i), 0) + 1)\n  arraySet(edit b[i].rows[0], 1, 5)\n  return a[1][0] * 100 + p.rows[1][0] * 10 + b[1].rows[0][1]\nend\nfunction pairTemp() returns Array<Int, 2>\n  return [10, 20]\nend\nfunction tempView() returns Int\n  return sliceGet(asSlice([1, 2, 3]), 1) + sliceGet(asSlice(pairTemp()), 0)\nend\nfunction branchWidth() returns Int\n  let x: UInt8 = 42\n  let y = if true\n    250\n  else\n    x\n  end\n  let z = match 0\n  case 0\n    1\n  else\n    x\n  end\n  return rotateLeft(y + z, 1) as Int\nend\nfunction entry() returns Int\n  return nestedPut() + tempView() + branchWidth()\nend\n";
    assert_eq!(int(src), 945 + 12 + 247);
}

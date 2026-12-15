mod common;

use sal_burnin::diff_emit::verify_wgsl_value;
use sal_burnin::diff_exec::wgsl_runner_available;
use sal_burnin::sal_interp::{EvalOutcome, EvalValue, eval_checked_module};

fn assert_wgsl_value(source: &str, entry: &str, expected: i32) {
    let module = common::check_sal(source);
    assert_eq!(
        eval_checked_module(&module, entry, 100_000).expect("interpret fixture"),
        EvalOutcome::Value(EvalValue::Int32(expected)),
    );
    if wgsl_runner_available() {
        verify_wgsl_value(&module, entry).expect("evaluate the emitted WGSL");
    }
}

#[test]
fn named_constructor_arguments_preserve_call_site_order() {
    // Sibling constructor arguments may not alias an `edit` (P0-5): `entry` pins the
    // name-to-field mapping, `nestedEntry` the order of a constructor inside a binary operand.
    let source = "\
record Cell
  v: Int32
end
record Pair
  first: Int32
  second: Int32
end
function bump(edit value: Int32) returns Int32 do
  value = value + (1 as Int32)
  return value
end
function entry() returns Int32 do
  var cell: Cell = Cell(v: (1 as Int32))
  let bumped: Int32 = bump(edit cell.v)
  let pair: Pair = Pair(second: bumped * (10 as Int32), first: cell.v)
  return pair.first
end
function nestedEntry() returns Int32 do
  var cell: Cell = Cell(v: (1 as Int32))
  return cell.v * (100 as Int32) + Pair(second: (0 as Int32), first: bump(edit cell.v)).first
end
";
    assert_wgsl_value(source, "entry", 2);
    assert_wgsl_value(source, "nestedEntry", 102);
}

#[test]
fn edit_wrapper_names_avoid_user_declarations_and_locals() {
    let source = "\
record Cell
  v: Int32
end
record sal_edit_bump_0_4Cell_1v_1
  v: Int32
end
function bump(edit value: Int32) returns Int32 do
  value = value + (1 as Int32)
  return value
end
function sal_edit_bump_0_4Cell_1v() returns Int32 do
  return (7 as Int32)
end
function entry() returns Int32 do
  var cell: Cell = Cell(v: (1 as Int32))
  let sal_edit_bump_0_4Cell_1v_2: Int32 = (11 as Int32)
  return bump(edit cell.v) + sal_edit_bump_0_4Cell_1v() + sal_edit_bump_0_4Cell_1v_2
end
";
    assert_wgsl_value(source, "entry", 20);
}

#[test]
fn logical_operators_short_circuit_edits_and_checked_faults() {
    for (lhs, op, expected) in [
        ("true", "or", 11),
        ("false", "or", 12),
        ("false", "and", 1),
        ("true", "and", 12),
    ] {
        let source = format!(
            "record Cell
  v: Int32
end
function bump(edit value: Int32) returns Bool do
  value = value + 1
  return true
end
function entry() returns Int32 do
  var cell: Cell = Cell(v: (1 as Int32))
  let lhs: Bool = {lhs}
  let result: Bool = lhs {op} bump(edit cell.v)
  if result
    return cell.v + 10
  end
  return cell.v
end
"
        );
        assert_wgsl_value(&source, "entry", expected);
    }

    for (lhs, op, expected) in [("true", "or", 1), ("false", "and", 0)] {
        let source = format!(
            "function entry() returns Int32 do
  let lhs: Bool = {lhs}
  if lhs {op} ((1 as Int32) / 0 == 0)
    return 1
  end
  return 0
end
"
        );
        assert_wgsl_value(&source, "entry", expected);
    }
}

#[test]
fn guarded_expressions_keep_operand_order_and_repeat_in_loop_conditions() {
    let source = "record Cell
  v: Int32
end
record Snapshot
  before: Int32
  ran: Bool
end
function bump(edit value: Int32) returns Bool do
  value = value + 1
  return true
end
function readFirst(before: Int32, ran: Bool) returns Int32 do
  if ran
    return before
  end
  return 0
end
function entry() returns Int32 do
  var cell: Cell = Cell(v: (1 as Int32))
  let packed: Int32 = cell.v * (10 as Int32) + (if true and bump(edit cell.v)
    (1 as Int32)
  else
    (0 as Int32)
  end)
  let snapshot: Snapshot = Snapshot(before: packed / (10 as Int32), ran: packed == (11 as Int32))
  let before: Int32 = readFirst(cell.v, snapshot.ran) + (if false or (true and bump(edit cell.v))
    (0 as Int32)
  else
    (100 as Int32)
  end)
  while (cell.v < 5) and bump(edit cell.v)
    cell.v = cell.v + 1
  end
  return snapshot.before * 100 + before * 10 + cell.v
end
";
    assert_wgsl_value(source, "entry", 125);
}

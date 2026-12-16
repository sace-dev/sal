mod common;

use common::{TempDir, output_text, sal};

fn run_sal(dir: &TempDir, name: &str, src: &str, entry: &str) -> std::process::Output {
    let path = dir.write(name, src);
    sal(dir.path(), &["run", path.to_str().expect("path"), entry])
}

#[test]
fn c4_closure_and_generic_refined_contracts_trap_at_runtime() {
    let dir = TempDir::new("audit_c4_runtime");
    let src = "\
public type Port = UInt16 where self >= 1 and self <= 65535
function zero() returns UInt16 do return 0 end
function id<a>(x: a) returns a do return x end

public function closureOk() returns Int do
  let f: Fn(Port) returns Port = function(p: Port) returns Port do return p end
  return f(80) as Int
end

public function closureBad() returns Int do
  let f: Fn(Port) returns Port = function(p: Port) returns Port do return p end
  return f(zero()) as Int
end

public function genericBad() returns Int do
  let p: Port = id<Port>(zero())
  return p as Int
end
";
    let ok = run_sal(&dir, "c4.sal", src, "closureOk");
    assert!(ok.status.success(), "closureOk failed:\n{}", output_text(&ok));
    let bad_clos = run_sal(&dir, "c4.sal", src, "closureBad");
    assert!(!bad_clos.status.success(), "closureBad MUST trap at runtime");
    let bad_gen = run_sal(&dir, "c4.sal", src, "genericBad");
    assert!(!bad_gen.status.success(), "genericBad MUST trap at runtime");
}

#[test]
fn c5_and_h1_unannotated_var_arrays_containers_and_option_result_trap_at_runtime() {
    let dir = TempDir::new("audit_c5_h1_runtime");
    let src = "\
public type Port = UInt16 where self >= 1 and self <= 65535
function zero() returns UInt16 do return 0 end
function valid() returns Port do return 80 end

public function trapUnannotatedVar() returns Int do
  var x = valid()
  x = zero()
  return x as Int
end

public function trapArrayLit() returns Int do
  let a: Array<Port, 2> = [zero(), 80]
  return arrayGet(a, 0) as Int
end

public function trapArrayRepeat() returns Int do
  let a: Array<Port, 2> = [zero(); 2]
  return arrayGet(a, 0) as Int
end

public function trapArraySet() returns Int do
  var a: Array<Port, 2> = [80, 443]
  arraySet(edit a, 0, zero())
  return arrayGet(a, 0) as Int
end

function writeSlice(edit s: Slice<Port>, v: UInt16) returns Unit do
  sliceSet(edit s, 0, v)
end

public function trapSliceSet() returns Int do
  var a: Array<Port, 2> = [80, 443]
  writeSlice(asEditSlice(edit a), zero())
  return arrayGet(a, 0) as Int
end

public function trapListPush() returns Int effects [alloc] do
  let xs: List<Port> = listNew()
  listPush(xs, zero())
  return listLength(xs)
end

public function trapMapSet() returns Int effects [alloc] do
  let m: Map<Port, Port> = mapNew()
  mapSet(m, 80, zero())
  return mapLength(m)
end

public function trapSetInsert() returns Int effects [alloc] do
  let s: Set<Port> = setNew()
  setInsert(s, zero())
  return setLength(s)
end

public function trapQueuePush() returns Int effects [alloc] do
  let q: Queue<Port> = queueNew()
  queuePush(q, zero())
  return queueLength(q)
end

public function trapPoolAlloc() returns Int effects [alloc] do
  let p: Pool<Port> = poolNew()
  let _ = poolAlloc(p, zero())
  return poolLength(p)
end

public function okOptionResult() returns Int do
  let o: Option<Port> = Some(80)
  let r: Result<Port, Int> = Ok(443)
  let a: Port = unwrapOr(o, 1)
  let b: Port = unwrapOr(r, 1)
  if a == 80 and b == 443
    return 0
  end
  return 1
end

public function trapOptionSome() returns Int do
  let o: Option<Port> = Some(zero())
  return unwrapOr(o, 80) as Int
end

public function trapResultOk() returns Int do
  let r: Result<Port, Int> = Ok(zero())
  return unwrapOr(r, 80) as Int
end
";
    let ok = run_sal(&dir, "c5h1.sal", src, "okOptionResult");
    assert!(ok.status.success(), "okOptionResult failed:\n{}", output_text(&ok));
    assert!(String::from_utf8_lossy(&ok.stdout).contains("okOptionResult([]) = 0"));

    for entry in [
        "trapUnannotatedVar",
        "trapArrayLit",
        "trapArrayRepeat",
        "trapArraySet",
        "trapSliceSet",
        "trapListPush",
        "trapMapSet",
        "trapSetInsert",
        "trapQueuePush",
        "trapPoolAlloc",
        "trapOptionSome",
        "trapResultOk",
    ] {
        let out = run_sal(&dir, "c5h1.sal", src, entry);
        assert!(
            !out.status.success(),
            "expected `{entry}` to trap at runtime, but it succeeded:\n{}",
            output_text(&out)
        );
    }
}

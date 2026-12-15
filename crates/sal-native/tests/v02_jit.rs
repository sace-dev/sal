mod common;

use common::{check_sal, lock_and_reset};
use sal_native::{JitError, compile_module_native};

/// Parse `src` without the checker: `sal check` rejects the reserved `sal_rt_*` extern names
/// these backend-hardening fixtures declare on purpose.
fn raw_runtime_sal(src: &str) -> sal_core::ast::Module {
    sal_core::parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"))
}

#[test]
fn executes_f64_layout_math_units_and_casts() {
    let src = r#"
unit Pixels: Float

record Rect
  width: Pixels
  height: Pixels
end

function lerp(a: Float, b: Float, t: Float) returns Float
do
  return a + (b - a) * t
end

function lerpPixels(a: Pixels, b: Pixels, t: Float) returns Pixels
do
  let af = a as Float
  let bf = b as Float
  return (af + (bf - af) * t) Pixels
end

function rectAreaNeg(w: Pixels, h: Pixels) returns Float
do
  let r = Rect(width: w, height: h)
  let area = (r.width as Float) * (r.height as Float)
  if area > 50.0
    return -(area / 2.0)
  end
  return area
end

function castRoundtrip(n: Int) returns Int
do
  let f = (n as Float) * 1.5 + 0.5
  return f as Int
end

function sum6(a: Float, b: Float, c: Float, d: Float, e: Float, f: Float) returns Float
do
  return a + b + c + d + e + f
end
"#;
    let module = check_sal(src);
    let compiled = compile_module_native(&module).expect("compile float module");

    assert_eq!(compiled.call_f64("lerp", &[10.0, 20.0, 0.25]).unwrap(), 12.5);
    assert_eq!(compiled.call_f64("lerpPixels", &[10.0, 20.0, 0.25]).unwrap(), 12.5);
    assert_eq!(compiled.call_f64("rectAreaNeg", &[10.0, 8.0]).unwrap(), -40.0);
    assert_eq!(compiled.call_f64("rectAreaNeg", &[4.0, 5.0]).unwrap(), 20.0);
    assert_eq!(compiled.call_i64("castRoundtrip", &[7]).unwrap(), 11);
    assert_eq!(
        compiled
            .call_f64("sum6", &[1.0, 2.0, 3.0, 4.0, 5.0, 6.0])
            .unwrap(),
        21.0
    );
    assert!(matches!(
        compiled.call_i64("lerp", &[1, 2, 3]),
        Err(JitError::SignatureMismatch { .. })
    ));
}

#[test]
fn executes_tagged_choice_match_payloads_and_sret() {
    let src = r#"
choice Shape
  Point
  Circle(radius: Int)
  Rect(width: Int, height: Int)
end

function makeShape(kind: Int, a: Int, b: Int) returns Shape
do
  match kind
    case 0
      return Point
    case 1
      return Circle(a)
    else
      return Rect(a, b)
  end
end

function area(shape: Shape) returns Int
do
  match shape
    case Point
      return 0
    case Circle(radius)
      let sq = radius * radius
      return 3 * sq
    case Rect(width, height)
      let product = width * height
      return product
  end
end

function shapeArea(kind: Int, a: Int, b: Int) returns Int
do
  let shape = makeShape(kind, a, b)
  return area(shape)
end

function inlineAndReassignArea() returns Int
do
  let mut shape = Point
  let a0 = area(shape)
  shape = Rect(4, 9)
  let a1 = area(shape)
  let a2 = area(Circle(5))
  return a0 + a1 + a2
end
"#;
    let module = check_sal(src);
    let compiled = compile_module_native(&module).expect("compile choice module");

    assert_eq!(compiled.call_i64("shapeArea", &[0, 0, 0]).unwrap(), 0);
    assert_eq!(compiled.call_i64("shapeArea", &[1, 4, 0]).unwrap(), 48);
    assert_eq!(compiled.call_i64("shapeArea", &[2, 6, 7]).unwrap(), 42);
    assert_eq!(compiled.call_i64("inlineAndReassignArea", &[]).unwrap(), 111);
}

#[test]
fn executes_f64_choice_payloads_and_bool_int_match() {
    let src = r#"
choice Metric
  Single(value: Float)
  Span(low: Float, high: Float)
end

function measure(metric: Metric) returns Float
do
  let mut out = 0.0
  match metric
    case Single(value)
      out = value
    case Span(low, high)
      out = high - low
  end
  return out
end

function metricDemo(low: Float, high: Float) returns Float
do
  let span = Span(low, high)
  let delta = measure(span)
  return delta + measure(Single(2.5))
end

function boolMatch(flag: Bool) returns Int
do
  match flag
    case true
      return 77
    case false
      return 33
  end
end
"#;
    let module = check_sal(src);
    let compiled = compile_module_native(&module).expect("compile float choice module");

    assert_eq!(compiled.call_f64("metricDemo", &[1.5, 9.5]).unwrap(), 10.5);
    assert_eq!(compiled.call_i64("boolMatch", &[1]).unwrap(), 77);
    assert_eq!(compiled.call_i64("boolMatch", &[0]).unwrap(), 33);
}

#[test]
fn executes_string_literals_and_collections_natively() {
    let _guard = lock_and_reset();
    let src = r#"
function stringDemo() returns Int
  effects [alloc]
do
  let a = "hello "
  let b = "sal"
  let joined = stringConcat(a, b)
  let empty = ""
  let ok = stringEquals(joined, "hello sal")
  let sub = stringSlice(joined, 6, 9)
  let subOk = stringEquals(sub, "sal")
  let first = stringByteAt(sub, 0)
  if ok and subOk and stringLength(empty) == 0
    return stringLength(joined) * 1000 + first
  end
  return -1
end

function collectionsDemo() returns Int
  effects [alloc]
do
  let items = listNew()
  listPush(items, 10)
  listPush(items, 20)
  listSet(items, 1, 25)
  let listSum = listGet(items, 0) + listGet(items, 1) + listLength(items)

  let pool = poolNew()
  let id0 = poolAlloc(pool, 100)
  let id1 = poolAlloc(pool, 200)
  poolSet(pool, id1, 250)
  let poolSum = poolGet(pool, id0) + poolGet(pool, id1) + poolLength(pool)

  let table = mapNew()
  mapSet(table, 7, 42)
  mapSet(table, 9, 58)
  let has7 = mapHas(table, 7)
  let mapSum = mapGet(table, 7) + mapGet(table, 9) + mapLength(table)
  if has7
    return listSum + poolSum + mapSum
  end
  return -1
end
"#;
    let module = check_sal(src);
    let compiled = compile_module_native(&module).expect("compile runtime builtins module");

    assert_eq!(
        compiled.call_i64("stringDemo", &[]).unwrap(),
        9 * 1000 + i64::from(b's')
    );
    // list: 10 + 25 + 2 = 37; pool: 100 + 250 + 2 = 352; map: 42 + 58 + 2 = 102; total = 491
    assert_eq!(compiled.call_i64("collectionsDemo", &[]).unwrap(), 491);
}

#[test]
fn executes_extern_fn_and_print_shims_natively() {
    let _guard = lock_and_reset();
    let src = r#"
extern function sal_rt_list_new() returns Int effects [alloc]
extern function sal_rt_list_push(handle: Int, val: Int) returns Int effects [alloc]
extern function sal_rt_list_get(handle: Int, idx: Int) returns Int
extern function sal_rt_str_len(s: String) returns Int

function externDemo() returns Int
  effects [alloc, io]
do
  let handle = sal_rt_list_new()
  sal_rt_list_push(handle, 40)
  let len = sal_rt_str_len("v02")
  let p1 = printInt(42)
  let p2 = printText("jit-ok")
  if p1 == 0 and p2 == 0
    return sal_rt_list_get(handle, 0) + len
  end
  return -1
end
"#;
    // `sal check` reserves `sal_rt_*` extern names; the backends must still lower raw ones.
    let module = raw_runtime_sal(src);
    let compiled = compile_module_native(&module).expect("compile extern function module");

    assert_eq!(compiled.call_i64("externDemo", &[]).unwrap(), 43);
}

const OOB_GETTER_TRAP_SAL: &str = r#"
function oobBytesGet() returns Int
  effects [alloc]
do
  let b: Bytes = bytesNew()
  let _ = bytesPush(b, 42)
  return bytesGet(b, 5) as Int
end

function negBytesGet() returns Int
  effects [alloc]
do
  let b: Bytes = bytesNew()
  let _ = bytesPush(b, 42)
  return bytesGet(b, -1) as Int
end

function oobListGet() returns Int
  effects [alloc]
do
  let xs = listNew()
  let _ = listPush(xs, 11)
  return listGet(xs, 5)
end

function missingMapGet() returns Int
  effects [alloc]
do
  let m = mapNew()
  let _ = mapSet(m, 1, 10)
  return mapGet(m, 42)
end

function oobPoolGet() returns Int
  effects [alloc]
do
  let p = poolNewBounded(2)
  let _ = poolAlloc(p, 7)
  return poolGet(p, 99)
end

function oobStringByteAt() returns Int
  effects [alloc]
do
  return stringByteAt("abc", 99)
end

function reversedStringSlice() returns Int
  effects [alloc]
do
  let sub = stringSlice("abc", 5, 2)
  return stringLength(sub)
end

function midUtf8StringSlice() returns Int
  effects [alloc]
do
  let sub = stringSlice("café", 0, 4)
  return stringLength(sub)
end

function validAllocGetters() returns Int
  effects [alloc]
do
  let b: Bytes = bytesNew()
  let _ = bytesPush(b, 42)
  let xs = listNew()
  let _ = listPush(xs, 11)
  let m = mapNew()
  let _ = mapSet(m, 1, 10)
  let p = poolNewBounded(2)
  let id = poolAlloc(p, 7)
  let sub = stringSlice("abc", 1, 3)
  let out = (bytesGet(b, 0) as Int) + listGet(xs, 0) + mapGet(m, 1) + poolGet(p, id) + stringByteAt(sub, 0)
  let _ = listDrop(xs)
  let _ = mapDrop(m)
  return out
end
"#;

#[test]
fn alloc_getters_trap_deterministically_on_oob_missing_and_stale() {
    let _guard = lock_and_reset();
    let module = check_sal(OOB_GETTER_TRAP_SAL);
    let compiled = compile_module_native(&module).expect("compile OOB getter trap module");

    for trap_fn in [
        "oobBytesGet",
        "negBytesGet",
        "oobListGet",
        "missingMapGet",
        "oobPoolGet",
        "oobStringByteAt",
        "reversedStringSlice",
        "midUtf8StringSlice",
    ] {
        let res = compiled.call_i64(trap_fn, &[]);
        assert!(
            matches!(res, Err(JitError::RuntimeTrap { .. })),
            "expected RuntimeTrap for `{trap_fn}`, got {res:?}"
        );
    }

    assert_eq!(
        compiled.call_i64("validAllocGetters", &[]).expect("valid getters"),
        42 + 11 + 10 + 7 + i64::from(b'b')
    );

    let artifact = sal_native::compile_module_object(&module).expect("compile AOT trap module");
    let tmp = common::TempDir::new("aot_oob_trap");
    let obj_path = tmp.path().join("oob.o");
    let exe_path = tmp.path().join("oob_trap_bin");
    std::fs::write(&obj_path, &artifact.object_bytes).expect("write oob.o");
    let c_main = "extern long long oobBytesGet(void);\nint main(void) { return (int)oobBytesGet(); }\n";
    sal_native::aot::link_c_harness(&obj_path, c_main, &exe_path).expect("link AOT trap exe");
    let status = std::process::Command::new(&exe_path)
        .status()
        .expect("execute AOT trap exe");
    assert!(
        !status.success(),
        "AOT binary must trap (non-zero/signal exit) on OOB bytesGet"
    );
}

#[test]
fn aot_direct_extern_trapping_getters_bail_on_arith_error() {
    let _guard = lock_and_reset();
    let sal = "\
extern function sal_rt_list_new() returns Int\n\
extern function sal_rt_list_get(h: Int, idx: Int) returns Int\n\
extern function sal_rt_str_slice(h: Int, lo: Int, hi: Int) returns Int\n\
function directExternOobList() returns Int\n  effects [alloc]\ndo\n  let h = sal_rt_list_new()\n  return sal_rt_list_get(h, 99)\nend\n\
function directExternBadSlice() returns Int\n  effects [alloc]\ndo\n  return sal_rt_str_slice(9999, 0, 1)\nend\n";
    let module = raw_runtime_sal(sal);
    let artifact = sal_native::compile_module_object(&module).expect("compile AOT direct extern");
    let tmp = common::TempDir::new("aot_direct_extern_trap");
    let obj_path = tmp.path().join("ext.o");
    std::fs::write(&obj_path, &artifact.object_bytes).expect("write ext.o");
    for fn_name in ["directExternOobList", "directExternBadSlice"] {
        let exe_path = tmp.path().join(fn_name);
        let c_main = format!("extern long long {fn_name}(void);\nint main(void) {{ return (int){fn_name}(); }}\n");
        sal_native::aot::link_c_harness(&obj_path, &c_main, &exe_path).expect("link AOT extern");
        let status = std::process::Command::new(&exe_path).status().expect("run AOT extern");
        assert!(!status.success(), "AOT direct extern `{fn_name}` must trap");
    }
}

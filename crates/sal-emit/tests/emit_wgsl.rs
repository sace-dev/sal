mod common;

use common::{assert_emit_unsupported, check_sal};
use sal_emit::{EmitTarget, emit_module};
use sal_core::ast::{
    CallArg, Expr, FnDecl, FnSig, Item, Module, Param, ParamMode, Span, Stmt, TypeExpr,
};
use sal_core::parse_module;

fn assert_wgsl_unsupported(module: &Module, substr: &str) {
    assert_emit_unsupported(module, EmitTarget::Wgsl, "wgsl", substr);
}

fn check_and_emit(src: &str) -> String {
    emit_module(&check_sal(src), EmitTarget::Wgsl).expect("emit WGSL")
}

#[test]
fn emits_vec3_dot_product_nested_structs_units_and_arrays() {
    assert_eq!(EmitTarget::parse("wgsl"), Some(EmitTarget::Wgsl));
    let src = "\
unit Meters: Float32\n\
record Vec3\n  x: Float32\n  y: Float32\n  z: Float32\nend\n\
record Transform\n  pos: Vec3\n  scale: Meters\nend\n\
function dotProduct(a: Vec3, b: Vec3) returns Float32\n  effects none\ndo\n\
  return a.x * b.x + a.y * b.y + a.z * b.z\n\
end\n\
function sumVec4(v: Array<Float32, 4>) returns Float32\n  effects none\ndo\n\
  let a: Float32 = arrayGet(v, 0)\n\
  let b: Float32 = arrayGet(v, 1)\n\
  let c: Float32 = arrayGet(v, 2)\n\
  let d: Float32 = arrayGet(v, 3)\n\
  let n: UInt32 = arrayLength(v) as UInt32\n\
  return (a + b + c + d) / (n as Float32)\n\
end\n\
function scaledOrigin(t: Transform) returns Vec3\n  effects none\ndo\n\
  let s: Float32 = t.scale as Float32\n\
  return Vec3(x: t.pos.x * s, y: t.pos.y * s, z: t.pos.z * s)\n\
end\n";
    let wgsl = check_and_emit(src);
    assert!(wgsl.contains("alias Meters = f32;"), "{wgsl}");
    assert!(wgsl.contains("struct Vec3 {\n    x: f32,\n    y: f32,\n    z: f32,\n}"), "{wgsl}");
    // SAL-MIR resolves `unit` fields to their base scalar; the alias is still declared.
    assert!(wgsl.contains("struct Transform {\n    pos: Vec3,\n    scale: f32,\n}"), "{wgsl}");
    assert!(wgsl.contains("fn dotProduct(a: Vec3, b: Vec3) -> f32 {"), "{wgsl}");
    assert!(wgsl.contains("fn sumVec4(v: array<f32, 4>) -> f32 {"), "{wgsl}");
    // `arrayLength(v) as UInt32` folds to the constant length with its explicit `u` suffix.
    assert!(wgsl.contains("let n: u32 = 4u;"), "{wgsl}");
    assert!(wgsl.contains("f32(n)"), "{wgsl}");
    assert!(wgsl.contains("Vec3("), "{wgsl}");
    assert!(!wgsl.contains("sal_fault"), "pure f32 module should not emit checked-int helpers:\n{wgsl}");
}

#[test]
fn emits_int32_uint32_float32_math_edit_ptr_and_while_loop() {
    let src = "\
record Vec3\n  x: Float32\n  y: Float32\n  z: Float32\nend\n\
function scaleInPlace(edit v: Vec3, k: Float32) returns Unit\n  effects none\ndo\n\
  v.x = v.x * k\n\
  v.y = v.y * k\n\
  v.z = v.z * k\n\
end\n\
function doubleScale(edit v: Vec3, k: Float32) returns Unit\n  effects none\ndo\n\
  scaleInPlace(edit v, k)\n\
  scaleInPlace(edit v, k)\n\
end\n\
function stepKernel(n: UInt32, offset: Int32, flag: Bool) returns Float32\n  effects none\ndo\n\
  let mut p: Vec3 = Vec3(x: 1.0, y: 2.0, z: 3.0)\n\
  let mut i: UInt32 = 0\n\
  let active: Bool = flag and not (offset < 0)\n\
  while i < n\n\
    if active or (i == 0)\n\
      doubleScale(edit p, 2.0)\n\
    else\n\
      p.x = p.x + (offset as Float32)\n\
    end\n\
    i = i + 1\n\
  end\n\
  let idx: Int32 = i as Int32\n\
  return p.x + (idx as Float32)\n\
end\n";
    let wgsl = check_and_emit(src);
    assert!(wgsl.contains("var<private> sal_fault: u32 = 0u;"), "{wgsl}");
    assert!(wgsl.contains("fn sal_add_u32(a: u32, b: u32) -> u32"), "{wgsl}");
    assert!(wgsl.contains("fn sal_u32_to_i32(a: u32) -> i32"), "{wgsl}");
    assert!(wgsl.contains("fn scaleInPlace(v: ptr<function, Vec3>, k: f32) {"), "{wgsl}");
    assert!(wgsl.contains("(*v).x = ((*v).x * k);"), "{wgsl}");
    assert!(wgsl.contains("scaleInPlace(v, k);"), "edit ptr forwarded directly:\n{wgsl}");
    assert!(wgsl.contains("var p: Vec3 = Vec3(1.0, 2.0, 3.0);"), "{wgsl}");
    assert!(wgsl.contains("let active: bool = (flag && !((offset < 0)));"), "{wgsl}");
    assert!(wgsl.contains("while ((i < n)) {"), "{wgsl}");
    assert!(wgsl.contains("if ((active || (i == 0u))) {"), "{wgsl}");
    assert!(wgsl.contains("doubleScale(&p, 2.0);"), "{wgsl}");
    assert!(wgsl.contains("i = sal_add_u32(i, 1u);"), "{wgsl}");
    assert!(wgsl.contains("sal_u32_to_i32(i)"), "{wgsl}");
    assert!(wgsl.contains("f32(idx)"), "{wgsl}");
}

#[test]
fn emits_checked_integer_arithmetic_and_casts_with_sal_fault() {
    let src = "\
unit Pixels: Int32\n\
function i32Ops(a: Int32, b: Int32) returns Int32\n  effects none\ndo\n\
  let s: Int32 = a + b\n\
  let d: Int32 = s - b\n\
  let p: Int32 = d * b\n\
  let q: Int32 = p / b\n\
  let r: Int32 = q % b\n\
  let ov: Int32 = 1000 + 2000\n\
  let mn: Int32 = -2147483648\n\
  return -r + ov + mn\n\
end\n\
function u32Ops(a: UInt32, b: UInt32) returns UInt32\n  effects none\ndo\n\
  let s: UInt32 = a + b\n\
  let d: UInt32 = s - b\n\
  let p: UInt32 = d * b\n\
  let q: UInt32 = p / b\n\
  return q % b\n\
end\n\
function checkedCasts(a: Int32, u: UInt32, f: Float32, px: Pixels) returns Int32\n  effects none\ndo\n\
  let u1: UInt32 = a as UInt32\n\
  let i1: Int32 = u as Int32\n\
  let i2: Int32 = f as Int32\n\
  let u2: UInt32 = f as UInt32\n\
  let px2: Pixels = (px as Int32 + 1) as Pixels\n\
  return i1 + i2 + (u1 as Int32) + (u2 as Int32) + (px2 as Int32)\n\
end\n";
    let wgsl = check_and_emit(src);
    for needle in [
        "var<private> sal_fault: u32 = 0u;",
        "fn sal_add_i32(a: i32, b: i32) -> i32",
        "fn sal_sub_i32(a: i32, b: i32) -> i32",
        "fn sal_mul_i32(a: i32, b: i32) -> i32",
        "fn sal_div_i32(a: i32, b: i32) -> i32",
        "fn sal_rem_i32(a: i32, b: i32) -> i32",
        "fn sal_neg_i32(a: i32) -> i32",
        "fn sal_add_u32(a: u32, b: u32) -> u32",
        "fn sal_sub_u32(a: u32, b: u32) -> u32",
        "fn sal_mul_u32(a: u32, b: u32) -> u32",
        "fn sal_div_u32(a: u32, b: u32) -> u32",
        "fn sal_rem_u32(a: u32, b: u32) -> u32",
        "fn sal_i32_to_u32(a: i32) -> u32",
        "fn sal_u32_to_i32(a: u32) -> i32",
        "fn sal_f32_to_i32(x: f32) -> i32",
        "fn sal_f32_to_u32(x: f32) -> u32",
        "sal_add_i32(a, b)",
        "sal_sub_i32(s, b)",
        "sal_mul_i32(d, b)",
        "sal_div_i32(p, b)",
        "sal_rem_i32(q, b)",
        // SAL-MIR folds the non-overflowing constant sum; `a + b` above still uses the helper.
        "let ov: i32 = 3000;",
        "let mn: i32 = -2147483648;",
        "sal_neg_i32(r)",
        "sal_add_u32(a, b)",
        "sal_sub_u32(s, b)",
        "sal_mul_u32(d, b)",
        "sal_div_u32(p, b)",
        "sal_rem_u32(q, b)",
        "sal_i32_to_u32(a)",
        "sal_u32_to_i32(u)",
        "sal_f32_to_i32(f)",
        "sal_f32_to_u32(f)",
        "let bits: u32 = bitcast<u32>(x);",
        "(bits & 0x7f800000u) == 0x7f800000u || x < -2147483648.0 || x >= 2147483648.0",
        "(bits & 0x7f800000u) == 0x7f800000u || x <= -1.0 || x >= 4294967296.0",
    ] {
        assert!(wgsl.contains(needle), "missing `{needle}` in:\n{wgsl}");
    }
    assert!(!wgsl.contains("x != x"), "WGSL must use bitcast<u32> NaN guard, not x != x:\n{wgsl}");
}

#[test]
fn rejects_effectful_functions() {
    for eff in ["alloc", "io", "log", "net", "hw", "ffi"] {
        let src = format!(
            "function impure(x: Float32) returns Float32\n  effects [{eff}]\ndo\n  return x\nend\n"
        );
        let module = check_sal(&src);
        assert_wgsl_unsupported(&module, "effectful");
    }
}

#[test]
fn rejects_gpu_illegal_types_and_items() {
    let cases = [
        ("function f(x: Decimal) returns Decimal\n  effects none\ndo\n  return x\nend\n", "Decimal"),
        ("function f(s: String) returns String\n  effects none\ndo\n  return s\nend\n", "String"),
        ("function f(x: Int64) returns Int64\n  effects none\ndo\n  return x\nend\n", "Int64"),
        ("function f(x: Int) returns Int\n  effects none\ndo\n  return x\nend\n", "Int"),
        ("function f(x: UInt64) returns UInt64\n  effects none\ndo\n  return x\nend\n", "UInt64"),
        ("function f(x: Int8) returns Int8\n  effects none\ndo\n  return x\nend\n", "Int8"),
        ("function f(x: Int16) returns Int16\n  effects none\ndo\n  return x\nend\n", "Int16"),
        ("function f(x: UInt8) returns UInt8\n  effects none\ndo\n  return x\nend\n", "UInt8"),
        ("function f(x: UInt16) returns UInt16\n  effects none\ndo\n  return x\nend\n", "UInt16"),
        ("function f(x: Float64) returns Float64\n  effects none\ndo\n  return x\nend\n", "Float64"),
        ("function f(x: Bytes) returns Bytes\n  effects none\ndo\n  return x\nend\n", "Bytes"),
        ("record Node\n  v: Float32\nend\nfunction f(p: Pool<Node>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Pool"),
        ("record Node\n  v: Float32\nend\nfunction f(id: Id<Node>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Id"),
        ("function f(xs: List<Float32>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "List"),
        ("function f(m: Map<UInt32, Float32>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Map"),
        ("function f(s: Secret<UInt32>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Secret"),
        ("function f(o: Option<Float32>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Option"),
        ("function f(r: Result<Float32, UInt32>) returns UInt32\n  effects none\ndo\n  return 0\nend\n", "Result"),
        ("choice Mode\n  Fast\n  Safe\nend\n", "choice"),
        ("interface Kernel\n  function run(x: Float32) returns Float32\n    effects none\nend\n", "interface"),
        ("extern function hostSin(x: Float32) returns Float32\n  effects [ffi]\n", "extern function"),
    ];
    for (src, expected) in cases {
        let module = parse_module(src)
            .unwrap_or_else(|e| panic!("parse `{expected}` case failed: {e}"));
        assert_wgsl_unsupported(&module, expected);
    }
    let zero_arr = Module {
        items: vec![Item::Fn(FnDecl {
            sig: FnSig {
                type_params: Vec::new(),
                namespace: Vec::new(),
                visibility: sal_core::Visibility::Public,
                name: "z".to_string(),
                params: vec![Param {
                    mode: ParamMode::Read,
                    name: "a".to_string(),
                    ty: TypeExpr::Array { elem: Box::new(TypeExpr::named("Float32")), size: 0 },
                    span: Span::default(),
                }],
                ret: TypeExpr::named("Unit"),
                effects: Default::default(),
                span: Span::default(),
            },
            contracts: Vec::new(),
            body: Vec::new(),
        })],
    };
    assert_wgsl_unsupported(&zero_arr, "zero-length Array");
}

#[test]
fn rejects_direct_and_mutual_recursion() {
    let direct_src = "\
function fact(n: Int32) returns Int32\n  effects none\ndo\n\
  if n <= 1\n    return 1\n  end\n\
  return n * fact(n - 1)\n\
end\n";
    let direct = check_sal(direct_src);
    assert_wgsl_unsupported(&direct, "recursive call");

    let mutual_src = "\
function ping(n: Int32) returns Int32\n  effects none\ndo\n\
  if n <= 0\n    return 0\n  end\n\
  return pong(n - 1)\n\
end\n\
function pong(n: Int32) returns Int32\n  effects none\ndo\n\
  if n <= 0\n    return 1\n  end\n\
  return ping(n - 1)\n\
end\n";
    let mutual = check_sal(mutual_src);
    assert_wgsl_unsupported(&mutual, "recursive call");
}

#[test]
fn rejects_aliased_edit_arguments() {
    let span = Span::default();
    let edit_param = |name: &str| Param {
        mode: ParamMode::Edit,
        name: name.to_string(),
        ty: TypeExpr::named("Float32"),
        span,
    };
    let edit_x = || CallArg {
        mode: ParamMode::Edit,
        name: None,
        expr: Expr::Var("x".to_string(), span),
        span,
    };
    let module = Module {
        items: vec![
            Item::Fn(FnDecl {
                sig: FnSig {
                    type_params: Vec::new(),
                    namespace: Vec::new(),
                    visibility: sal_core::Visibility::Public,
                    name: "swapF32".to_string(),
                    params: vec![edit_param("a"), edit_param("b")],
                    ret: TypeExpr::named("Unit"),
                    effects: Default::default(),
                    span,
                },
                contracts: Vec::new(),
                body: vec![Stmt::Return { value: None, span }],
            }),
            Item::Fn(FnDecl {
                sig: FnSig {
                    type_params: Vec::new(),
                    namespace: Vec::new(),
                    visibility: sal_core::Visibility::Public,
                    name: "caller".to_string(),
                    params: Vec::new(),
                    ret: TypeExpr::named("Float32"),
                    effects: Default::default(),
                    span,
                },
                contracts: Vec::new(),
                body: vec![
                    Stmt::Let {
                        mutable: true,
                        name: "x".to_string(),
                        ty: Some(TypeExpr::named("Float32")),
                        value: Expr::FloatLit(1.0, "1.0".to_string(), span),
                        span,
                    },
                    Stmt::Expr {
                        expr: Expr::Call {
                            callee: "swapF32".to_string(),
                            args: vec![edit_x(), edit_x()],
                            span,
                            type_args: Vec::new(),
                        },
                        span,
                    },
                    Stmt::Return {
                        value: Some(Expr::Var("x".to_string(), span)),
                        span,
                    },
                ],
            }),
        ],
    };
    assert_wgsl_unsupported(&module, "aliased");
}

#[test]
fn lowers_edit_of_record_fields_through_whole_variable_wrappers() {
    let wgsl = check_and_emit(
        "record Cell\n  v: Int32\nend\n\
         function bump(edit x: Int32) returns Int32\n  effects none\ndo\n  x = x + (1 as Int32)\n  return x\nend\n\
         function twice(edit c: Cell) returns Int32\n  effects none\ndo\n  let a: Int32 = bump(edit c.v)\n  return a + bump(edit c.v)\nend\n",
    );
    // Core WGSL rejects `&(c.v)` as an argument; the callee must receive a whole `var`.
    assert!(!wgsl.contains("&("), "{wgsl}");
    assert_eq!(wgsl.matches("fn sal_edit_bump_0_4Cell_1v(sal_argument0: ptr<function, Cell>) -> i32 {").count(), 1, "{wgsl}");
    assert!(wgsl.contains("var sal_field0: i32 = (*sal_argument0).v;"), "{wgsl}");
    assert!(wgsl.contains("(*sal_argument0).v = sal_field0;"), "{wgsl}");
    assert!(wgsl.contains("sal_edit_bump_0_4Cell_1v(c)"), "edit parameter forwarded as the root pointer:\n{wgsl}");
    // Dependency order: callee, then the shared wrapper, then its first user.
    let at = |needle: &str| wgsl.find(needle).expect(needle);
    assert!(at("fn bump(") < at("fn sal_edit_bump") && at("fn sal_edit_bump") < at("fn twice("), "{wgsl}");
}

#[test]
fn guards_edit_wrappers_and_checked_operations_on_logical_rhs() {
    let wgsl = check_and_emit(
        "record Cell
  v: Int32
end
function bump(edit value: Int32) returns Bool do
  value = value + 1
  return true
end
function probe(left: Bool, right: Bool, edit cell: Cell) returns Bool do
  return left or (right and bump(edit cell.v))
end
function checked(flag: Bool) returns Bool do
  return flag and ((1 as Int32) / 0 == 0)
end
",
    );
    assert!(
        wgsl.contains(concat!(
            "    var sal_temp1: bool = left;\n",
            "    if (!sal_temp1) {\n",
            "        var sal_temp0: bool = right;\n",
            "        if (sal_temp0) {\n",
            "            sal_temp0 = sal_edit_bump_0_4Cell_1v(cell);\n",
            "        }\n",
            "        sal_temp1 = sal_temp0;\n",
            "    }\n",
            "    return sal_temp1;\n",
        )),
        "{wgsl}",
    );
    assert!(
        wgsl.contains(concat!(
            "    var sal_temp0: bool = flag;\n",
            "    if (sal_temp0) {\n",
            "        sal_temp0 = (sal_div_i32(1, 0) == 0);\n",
            "    }\n",
        )),
        "{wgsl}",
    );
}

/// Validates `wgsl` with Naga when `SAL_NAGA_BIN` or a `naga` on `PATH` runs.
fn naga_validate_if_available(wgsl: &str) {
    let bin = std::env::var("SAL_NAGA_BIN").unwrap_or_else(|_| "naga".to_string());
    if !std::process::Command::new(&bin).arg("--version").output().is_ok_and(|o| o.status.success()) {
        return;
    }
    let dir = common::TempDir::new("wgsl_idents_naga");
    let path = dir.path().join("idents.wgsl");
    std::fs::write(&path, wgsl).expect("write WGSL");
    let out = std::process::Command::new(&bin).arg(&path).output().expect("spawn naga");
    assert!(out.status.success(), "naga rejected:\n{wgsl}\nstderr: {}", String::from_utf8_lossy(&out.stderr));
}

/// SEAM-7: pure Core32 Mode A closures (`read`, `edit` and empty captures, `twice` forwarding)
/// specialize into `__sal_closure_<n>` / `__sal_ho_<n>` with `__sal_k*` parameters, and WGSL
/// reserves `_` and every `__`-prefixed name: each is escaped injectively, user names included.
#[test]
fn escapes_reserved_double_underscore_names_of_mode_a_closures() {
    let wgsl = check_and_emit("\
function apply(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return f(x)\nend\n\
function twice(x: Int32, f: Fn(Int32) returns Int32) returns Int32\n  return apply(apply(x, f), f)\nend\n\
function sal_esc__sal_closure_0(x: Int32) returns Int32\n  return x\nend\n\
record Pt\n  __v: Int32\nend\n\
function pick(__p: Pt) returns Int32\n  let __w: Int32 = __p.__v\n  let __w: Int32 = __w + 1\n  return __w\nend\n\
function run(k: Int32) returns Int32\n  let scale: Int32 = k + 3\n  var acc: Int32 = 0\n\
  let scaled = apply(k, function(v: Int32) returns Int32 do\n    return v * scale\n  end)\n\
  let counted = apply(k, function(v: Int32) returns Int32 do\n    acc = acc + v + 1\n    return acc\n  end)\n\
  let bumped = apply(k, function(v: Int32) returns Int32 do\n    return v + 7\n  end)\n\
  let fwd = twice(k, function(v: Int32) returns Int32 do\n    acc = acc + 1\n    return v * 2 + scale\n  end)\n\
  return scaled + counted + bumped + fwd + acc + sal_esc__sal_closure_0(k) + pick(Pt(__v: k))\nend\n");
    let is_reserved = |t: &&str| t.starts_with("__") || *t == "_";
    let reserved: Vec<&str> = wgsl.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).filter(is_reserved).collect();
    assert!(reserved.is_empty(), "reserved WGSL identifiers {reserved:?}:\n{wgsl}");
    for needle in [
        "fn sal_esc__sal_closure_0(scale: i32, v: i32) -> i32 {",
        "fn sal_esc__sal_closure_1(acc: ptr<function, i32>, v: i32) -> i32 {",
        "fn sal_esc__sal_closure_2(v: i32) -> i32 {",
        "fn sal_esc__sal_ho_0(x: i32, sal_esc__sal_k1_0: i32) -> i32 {",
        "return sal_esc__sal_closure_1(sal_esc__sal_k1_0, x);",
        "fn sal_escsal_esc__sal_closure_0(x: i32) -> i32 {",
        "    sal_esc__v: i32,",
        "fn pick(sal_esc__p: Pt) -> i32 {",
        "let sal_esc__w_sal1: i32 = sal_add_i32(sal_esc__w, 1);",
    ] {
        assert!(wgsl.contains(needle), "missing `{needle}`:\n{wgsl}");
    }
    naga_validate_if_available(&wgsl);
}

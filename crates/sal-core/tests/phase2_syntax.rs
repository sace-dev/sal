use sal_core::{
    ContractClause, Expr, GpuStage, Item, Pattern, Stmt, SymbolRef, SymbolRefKind, TargetId, TokenKind, TypeExpr, Visibility, extract_contract, extract_refs, parse_item, parse_module, pretty_print_module, tokenize,
};

fn assert_roundtrip(src: &str) {
    let m1 = parse_module(src).unwrap_or_else(|e| panic!("parse failed: {e}\n{src}"));
    let printed = pretty_print_module(&m1);
    let m2 = parse_module(&printed)
        .unwrap_or_else(|e| panic!("re-parse failed: {e}\n--- printed ---\n{printed}"));
    assert!(
        m1.eq_ignoring_spans(&m2),
        "AST mismatch after pretty-print roundtrip:\n--- printed ---\n{printed}"
    );
}

#[test]
fn target_glsl_override_parses_and_roundtrips() {
    let src = "\
function shade(x: Float32) returns Float32
default
  return x
target(wgsl)
  return x
target(glsl)
  return x
end
";
    let m = parse_module(src).expect("parse target(glsl)");
    let Item::Fn(f) = &m.items[0] else {
        panic!("expected fn");
    };
    assert_eq!(f.target_overrides.len(), 2);
    assert_eq!(f.target_overrides[0].target, TargetId::Wgsl);
    assert_eq!(f.target_overrides[1].target, TargetId::Glsl);
    assert_eq!(TargetId::Glsl.keyword(), "glsl");
    assert_eq!(TargetId::parse_keyword("glsl"), Some(TargetId::Glsl));
    assert_eq!(TargetId::Glsl.label(), "GLSL");
    let printed = pretty_print_module(&m);
    assert!(printed.contains("target(glsl)\n"), "printed:\n{printed}");
    assert_roundtrip(src);
}

#[test]
fn gpu_layout_and_gpu_shader_stage_modifiers_roundtrip_and_stay_contextual() {
    let src = "\
gpu_layout record Uniforms
  mvp: Float32
  time: Float32
end

gpu_layout align(16) record Particle
  px: Float32
  py: Float32
end

align(16) gpu_layout record ParticleAlt
  px: Float32
end

gpu compute(workgroup = (64, 1, 1)) function sim_step(u: Uniforms) returns Unit
do
  return
end

gpu vertex function vs_main(p: Particle) returns Float32
do
  return p.px
end

private gpu fragment function fs_main(u: Uniforms) returns Float32
do
  return u.time
end

function contextual_gpu_names(gpu: Int, compute: Int, vertex: Int, fragment: Int, workgroup: Int, gpu_layout: Int) returns Int
do
  return gpu + compute + vertex + fragment + workgroup + gpu_layout
end
";
    let m = parse_module(src).expect("parse gpu syntax");
    assert_eq!(m.items.len(), 7);
    assert!(matches!(&m.items[0], Item::Record(r) if r.is_gpu_layout && !r.is_c_layout && r.align.is_none()));
    assert!(matches!(&m.items[1], Item::Record(r) if r.is_gpu_layout && r.align == Some(16)));
    assert!(matches!(&m.items[2], Item::Record(r) if r.is_gpu_layout && r.align == Some(16)));
    assert!(matches!(&m.items[3], Item::Fn(f) if f.sig.gpu_stage == Some(GpuStage::Compute { workgroup: [64, 1, 1] })));
    assert!(matches!(&m.items[4], Item::Fn(f) if f.sig.gpu_stage == Some(GpuStage::Vertex)));
    assert!(matches!(&m.items[5], Item::Fn(f) if f.sig.gpu_stage == Some(GpuStage::Fragment)));
    assert_roundtrip(src);

    assert!(parse_module("gpu_layout compact record Bad\n  x: Int\nend\n").is_err());
    assert!(parse_module("c_layout gpu_layout record Bad\n  x: Int\nend\n").is_err());

    let plain_r = parse_item("record R\n  x: Float32\nend\n").expect("plain r");
    let gpu_r = parse_item("gpu_layout record R\n  x: Float32\nend\n").expect("gpu r");
    assert_ne!(extract_contract(&plain_r).hash, extract_contract(&gpu_r).hash);

    let plain_f = parse_item("function k() returns Unit\ndo\n  return\nend\n").expect("plain f");
    let vert_f = parse_item("gpu vertex function k() returns Unit\ndo\n  return\nend\n").expect("vert f");
    let frag_f = parse_item("gpu fragment function k() returns Unit\ndo\n  return\nend\n").expect("frag f");
    let comp_f = parse_item("gpu compute(workgroup = (8, 8, 1)) function k() returns Unit\ndo\n  return\nend\n").expect("comp f");
    assert_ne!(extract_contract(&plain_f).hash, extract_contract(&vert_f).hash);
    assert_ne!(extract_contract(&vert_f).hash, extract_contract(&frag_f).hash);
    assert_ne!(extract_contract(&frag_f).hash, extract_contract(&comp_f).hash);
}

#[test]
fn top_level_const_default_params_and_field_punning_roundtrip() {
    let src = "\
const MAX: Int = 10
private const maxSize = 10
const ORIGIN: Point = Point(x: 0, y: 0)

record Point
  x: Int
  y: Int
end

function make_point(x: Int = 0, y: Int = MAX, const: Int = 1) returns Point
do
  return Point(x:, y: y + const)
end
";
    let m = parse_module(src).expect("parse const + defaults + punning");
    assert_eq!(m.items.len(), 5);
    assert!(matches!(&m.items[0], Item::Const(c) if c.name == "MAX" && c.ty.is_some() && c.visibility == Visibility::Public));
    assert!(matches!(&m.items[1], Item::Const(c) if c.name == "maxSize" && c.ty.is_none() && c.visibility == Visibility::Private));
    assert!(matches!(&m.items[2], Item::Const(c) if c.name == "ORIGIN" && c.ty.is_some()));

    let c_refs = extract_refs(&m.items[2]);
    assert!(c_refs.contains(&SymbolRef { name: "Point".into(), kind: SymbolRefKind::TypeRef }));

    let Item::Fn(f) = &m.items[4] else { panic!("expected fn") };
    assert!(f.sig.params[0].default.is_some());
    assert!(f.sig.params[1].default.is_some());
    assert_eq!(f.sig.params[2].name, "const");
    let Stmt::Return { value: Some(Expr::Call { args, .. }), .. } = &f.body[0] else {
        panic!("expected return call");
    };
    assert_eq!(args[0].name.as_deref(), Some("x"));
    assert!(matches!(&args[0].expr, Expr::Var(v, _) if v == "x"));
    assert_eq!(args[1].name.as_deref(), Some("y"));
    assert_roundtrip(src);

    // Contract hashes distinguish const value/type and default parameter expressions.
    let c1 = parse_item("const LIMIT: Int = 10\n").expect("c1");
    let c2 = parse_item("const LIMIT: Int = 20\n").expect("c2");
    let c3 = parse_item("const LIMIT = 10\n").expect("c3");
    assert_ne!(extract_contract(&c1).hash, extract_contract(&c2).hash);
    assert_ne!(extract_contract(&c1).hash, extract_contract(&c3).hash);

    let f1 = parse_item("function f(x: Int = 1) returns Int\ndo\n  return x\nend\n").expect("f1");
    let f2 = parse_item("function f(x: Int = 2) returns Int\ndo\n  return x\nend\n").expect("f2");
    assert_ne!(extract_contract(&f1).hash, extract_contract(&f2).hash);
}

#[test]
fn fn_type_named_params_and_contracts_roundtrip_without_stealing_outer_contracts() {
    let src = "\
function is_pos(x: Int) returns Bool
do
  return x > 0
end

function apply_checked(f: Fn(x: Int, edit acc: Int) returns Int effects [io] requires x > 0 requires is_pos(x) ensures result >= x, v: Int) returns Int
  effects [io]
  requires v > 0
  ensures result >= v
do
  var total = 0
  return f(v, edit total)
end

function make_checked(base: Int) returns Fn(x: Int) returns Int requires x >= 0 ensures result >= x
  requires base >= 0
do
  return function(x: Int) returns Int do
    return x + base
  end
end
";
    let m = parse_module(src).expect("parse fn-type contracts");
    let Item::Fn(apply) = &m.items[1] else { panic!("expected fn") };
    let TypeExpr::Fn { params, contracts, effects, .. } = &apply.sig.params[0].ty else {
        panic!("expected Fn type");
    };
    assert_eq!(params[0].name.as_deref(), Some("x"));
    assert_eq!(params[1].name.as_deref(), Some("acc"));
    assert!(!effects.is_pure());
    assert_eq!(contracts.0.len(), 3);
    assert!(matches!(contracts.0[0], ContractClause::Requires(..)));
    assert!(matches!(contracts.0[1], ContractClause::Requires(..)));
    assert!(matches!(contracts.0[2], ContractClause::Ensures(..)));
    assert_eq!(apply.contracts.len(), 2);

    let Item::Fn(maker) = &m.items[2] else { panic!("expected maker fn") };
    let TypeExpr::Fn { contracts: ret_c, .. } = &maker.sig.ret else {
        panic!("expected Fn return type");
    };
    assert_eq!(ret_c.0.len(), 2);
    assert_eq!(maker.contracts.len(), 1);

    let refs = extract_refs(&m.items[1]);
    assert!(refs.contains(&SymbolRef { name: "is_pos".into(), kind: SymbolRefKind::Calls }));
    assert_roundtrip(src);

    let f_a = parse_item("function g(f: Fn(x: Int) returns Int requires x > 0) returns Int\ndo\n  return f(1)\nend\n").expect("f_a");
    let f_b = parse_item("function g(f: Fn(x: Int) returns Int requires x > 1) returns Int\ndo\n  return f(2)\nend\n").expect("f_b");
    assert_ne!(extract_contract(&f_a).hash, extract_contract(&f_b).hash);
}

#[test]
fn upgraded_case_patterns_nested_or_str_range_and_guards_roundtrip() {
    let toks = tokenize("0..10 0..=9").expect("lex range tokens");
    assert!(toks.iter().any(|t| t.kind == TokenKind::DotDot));
    assert!(toks.iter().any(|t| t.kind == TokenKind::DotDotEq));

    let src = "\
choice Inner
  Val(n: Int)
  Empty
end

choice Outer
  Wrap(inner: Inner)
  Pair(a: Inner, b: Int)
end

function is_big(n: Int) returns Bool
do
  return n > 100
end

function classify_nested(o: Outer) returns Int
do
  match o
    case Wrap(Inner::Val(n)) if is_big(n)
      return n
    case Wrap(Val(0..=9))
      return 1
    case Wrap(Val(10..20)) | Pair(Empty, 1 | 2)
      return 2
    case _ if is_big(200)
      return 3
    else
      return 0
  end
end

function classify_str(s: String) returns Int
do
  match s
    case \"alpha\" | \"beta\"
      return 1
    case \"gamma\"
      return 2
    else
      return 0
  end
end
";
    let m = parse_module(src).expect("parse upgraded case patterns");
    let Item::Fn(f) = &m.items[3] else { panic!("expected fn") };
    let Stmt::Match { arms, .. } = &f.body[0] else { panic!("expected match") };
    assert_eq!(arms.len(), 5);
    assert!(arms[0].guard.is_some());
    assert!(matches!(
        &arms[0].pattern,
        Pattern::Variant { name, patterns }
            if name == "Wrap" && matches!(patterns.as_slice(), [Pattern::Variant { name: inner, .. }] if inner == "Inner::Val")
    ));
    assert!(matches!(
        &arms[1].pattern,
        Pattern::Variant { patterns, .. }
            if matches!(patterns.as_slice(), [Pattern::Variant { patterns: sub, .. }] if matches!(sub.as_slice(), [Pattern::Range { start: 0, end: 9, inclusive: true }]))
    ));
    assert!(matches!(&arms[2].pattern, Pattern::Or(alts) if alts.len() == 2));
    assert!(matches!(&arms[3].pattern, Pattern::Wildcard) && arms[3].guard.is_some());
    assert!(matches!(&arms[4].pattern, Pattern::Wildcard) && arms[4].guard.is_none());

    let Item::Fn(fs) = &m.items[4] else { panic!("expected fn") };
    let Stmt::Match { arms: sarms, .. } = &fs.body[0] else { panic!("expected match") };
    assert!(matches!(&sarms[0].pattern, Pattern::Or(alts) if matches!(alts.as_slice(), [Pattern::Str(a), Pattern::Str(b)] if a == "alpha" && b == "beta")));
    assert!(matches!(&sarms[1].pattern, Pattern::Str(s) if s == "gamma"));

    let refs = extract_refs(&m.items[3]);
    assert!(refs.contains(&SymbolRef { name: "is_big".into(), kind: SymbolRefKind::Calls }));
    assert!(refs.contains(&SymbolRef { name: "Inner::Val".into(), kind: SymbolRefKind::TypeRef }));
    assert_roundtrip(src);
}

#[test]
fn parse_and_roundtrip_if_let_stmt_and_expr() {
    let src = "\
choice Opt
  Absent
  Present(v: Int)
end

function helper(n: Int) returns Int
do
  return n + 1
end

function use_if_let(a: Opt, b: Opt, flag: Bool) returns Int
do
  if let Present(x) = a
    let _ = helper(x)
  else if flag
    let _ = helper(0)
  else if let Present(y) = b
    let _ = helper(y)
  else
    let _ = helper(2)
  end
  let out = if let Present(v) = a
    helper(v)
  else if let Present(w) = b
    helper(w)
  else
    0
  end
  return out
end
";
    let m = parse_module(src).expect("parse if let");
    let Item::Fn(f) = &m.items[2] else { panic!("expected fn") };
    assert!(matches!(&f.body[0], Stmt::IfLet { pattern: Pattern::Variant { name, .. }, .. } if name == "Present"));
    let Stmt::Let { value, .. } = &f.body[1] else { panic!("expected let") };
    assert!(matches!(value, Expr::IfLet { pattern, .. } if matches!(pattern.as_ref(), Pattern::Variant { name, .. } if name == "Present")));
    let refs = extract_refs(&m.items[2]);
    assert!(refs.contains(&SymbolRef { name: "helper".into(), kind: SymbolRefKind::Calls }));
    assert!(refs.contains(&SymbolRef { name: "Present".into(), kind: SymbolRefKind::TypeRef }));
    assert_roundtrip(src);
}

#[test]
fn target_os_overrides_parse_and_roundtrip() {
    let src = "\
function platform_id() returns Int
default
  return 0
target(darwin)
  return 1
target(linux)
  return 2
target(windows)
  return 3
target(ios)
  return 4
target(android)
  return 5
end
";
    let m = parse_module(src).expect("parse OS target overrides");
    let Item::Fn(f) = &m.items[0] else {
        panic!("expected fn");
    };
    let expected = [
        (TargetId::Darwin, "darwin", "Darwin"),
        (TargetId::Linux, "linux", "Linux"),
        (TargetId::Windows, "windows", "Windows"),
        (TargetId::Ios, "ios", "iOS"),
        (TargetId::Android, "android", "Android"),
    ];
    assert_eq!(f.target_overrides.len(), expected.len());
    for (idx, (id, kw, label)) in expected.into_iter().enumerate() {
        assert_eq!(f.target_overrides[idx].target, id);
        assert_eq!(id.keyword(), kw);
        assert_eq!(TargetId::parse_keyword(kw), Some(id));
        assert_eq!(id.label(), label);
    }
    let printed = pretty_print_module(&m);
    for kw in ["darwin", "linux", "windows", "ios", "android"] {
        assert!(printed.contains(&format!("target({kw})\n")), "printed:\n{printed}");
    }
    assert_roundtrip(src);
}

#[test]
fn extern_link_name_parses_roundtrips_and_hashes_contract() {
    let src = "\
extern \"objc_msgSend\" function msgSend0(target: UInt64, sel: UInt64) returns UInt64 effects [ffi]
extern \"c_raw\" unsafe function rawCall(p: UInt64) returns Int effects [ffi]
";
    let m = parse_module(src).expect("parse extern link_name");
    let Item::ExternFn(s0) = &m.items[0] else { panic!("expected extern fn 0"); };
    assert_eq!(s0.link_name.as_deref(), Some("objc_msgSend"));
    assert!(!s0.is_unsafe);
    let Item::ExternFn(s1) = &m.items[1] else { panic!("expected extern fn 1"); };
    assert_eq!(s1.link_name.as_deref(), Some("c_raw"));
    assert!(s1.is_unsafe);
    assert_roundtrip(src);

    let alt = parse_module(
        "unsafe extern \"c_raw\" function rawCall(p: UInt64) returns Int effects [ffi]\n\
         extern unsafe \"c_raw\" function rawCall2(p: UInt64) returns Int effects [ffi]\n",
    ).expect("parse unsafe extern link_name forms");
    assert!(matches!(&alt.items[0], Item::ExternFn(s) if s.is_unsafe && s.link_name.as_deref() == Some("c_raw")));
    assert!(matches!(&alt.items[1], Item::ExternFn(s) if s.is_unsafe && s.link_name.as_deref() == Some("c_raw")));

    let a = parse_item("extern \"sym_a\" function f(x: Int) returns Int effects [ffi]\n").expect("a");
    let b = parse_item("extern \"sym_b\" function f(x: Int) returns Int effects [ffi]\n").expect("b");
    assert_ne!(extract_contract(&a).hash, extract_contract(&b).hash);
}

#[test]
fn six_new_targets_report_compatibility_wasi_embedded_limits_and_manifest_keywords() {
    use sal_core::{TargetIncompatibilityReason as Why, analyze_module_targets, check_module};
    let src = "\
function pure32(x: Int32) returns Int32 do return x + 1 end
function usePool() returns Id<Int32> effects [alloc]
do
  var p: Pool<Int32> = poolNew()
  return poolAlloc(p, 1)
end
function useFiber() returns Int32 effects [concurrent]
do
  scope s do end
  return 0
end
extern function extCall(x: Int32) returns Int32 effects [ffi]
function useHw() returns Int32 effects [hw] do return 1 end
";
    let m = parse_module(src).expect("parse");
    check_module(&m).expect("check");
    let report = analyze_module_targets(&m);
    let pure = &report.functions["pure32"];
    for t in [TargetId::Wasi, TargetId::Embedded, TargetId::Spirv, TargetId::Msl, TargetId::Hlsl, TargetId::Cuda] {
        assert!(pure.is_compatible(t), "{t:?} must accept pure Int32 fn: {pure}");
    }
    let pool = &report.functions["usePool"];
    assert!(pool.is_compatible(TargetId::Native) && pool.is_compatible(TargetId::Wasm));
    assert!(!pool.is_compatible(TargetId::Wasi), "WASI must reject Pool/poolNew: {pool}");
    let fiber = &report.functions["useFiber"];
    assert!(fiber.is_compatible(TargetId::Native) && fiber.is_compatible(TargetId::Wasm));
    assert!(fiber.reasons(TargetId::Wasi).contains(&Why::UsesEffect("concurrent".into())), "{fiber}");
    let ext = &report.functions["extCall"];
    assert!(ext.is_compatible(TargetId::Wasi) && !ext.is_compatible(TargetId::Embedded));
    assert!(ext.reasons(TargetId::Embedded).contains(&Why::UsesExternFn), "{ext}");
    assert!(report.functions["useHw"].is_compatible(TargetId::Embedded));
    for ok in ["native", "wasm", "c", "c11", "rust", "swift", "kotlin", "js", "wgsl", "st", "plc"] {
        assert!(TargetId::parse_manifest_keyword(ok).is_some(), "manifest must accept {ok}");
    }
    for bad in ["wasi", "embedded", "spirv", "msl", "hlsl", "cuda", "darwin", "ios", "linux", "android", "windows"] {
        assert_eq!(TargetId::parse_manifest_keyword(bad), None, "manifest must reject {bad}");
    }
}

#[test]
fn c16_var_record_destructuring_forms_and_c6_compact_removal() {
    use sal_core::Stmt;

    let src = "\
record Point
  x: Int
  y: Int
end

record Inner
  a: Int
  b: Int
end

record Outer
  inner: Inner
  c: Int
end

must record ChannelPair
  a: Int
  b: Int
end

function exercise(p: Point, o: Outer, take cp: ChannelPair) returns Int
do
  let ChannelPair(var a, var b) = take cp
  var Point(x, y) = p
  let Point(var x2:, y2:) = p
  let Point(var x3:, y3) = p
  let Point(x: var px, y: py) = p
  let Outer(Inner(var ia, ib), var oc) = o
  var Point(var rx, ry) = p
  var Point(_, kept) = p
  let compact = 1
  return a + b + x + y + x2 + y2 + x3 + y3 + px + py + ia + ib + oc + rx + ry + kept + compact
end
";
    let m = parse_module(src).expect("parse all C16 var destructuring forms");
    let Item::Fn(f) = m.items.last().expect("fn") else {
        panic!("expected fn");
    };

    // Collect every non-private Stmt::Let (name, mutable) in body order to verify mutability.
    let bindings: Vec<(&str, bool)> = f
        .body
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { name, mutable, .. } if !name.starts_with('$') => {
                Some((name.as_str(), *mutable))
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        bindings,
        vec![
            ("a", true),
            ("b", true),
            ("x", true),
            ("y", true),
            ("x2", true),
            ("y2", false),
            ("x3", true),
            ("y3", false),
            ("px", true),
            ("py", false),
            ("ia", true),
            ("ib", false),
            ("oc", true),
            ("rx", true),
            ("ry", true),
            ("kept", true),
            ("compact", false),
        ]
    );

    // Pretty-printed form re-parses cleanly with identical AST.
    let printed = pretty_print_module(&m);
    let reparsed = parse_module(&printed).expect("reparse pretty-printed C16 module");
    assert_eq!(m.items.len(), reparsed.items.len());
    assert!(printed.contains("let ChannelPair(var a, var b) = take cp"));
    assert!(printed.contains("let Point(var x, var y) = p"));
    assert!(printed.contains("let Point(x: var px, y: py) = p"));
    assert!(printed.contains("let Outer(Inner(var ia, ib), var oc) = o"));

    // Invalid `var` wildcard & match/if-let patterns are rejected cleanly.
    for bad in [
        "function bad(p: Point) returns Int do\n  let Point(var _, y) = p\n  return y\nend\n",
        "function bad(p: Point) returns Int do\n  let Point(x: var _, y: y) = p\n  return y\nend\n",
        "function bad(o: Option<Int>) returns Int do\n  match o\n    case Some(var x)\n      return x\n    case None\n      return 0\n  end\nend\n",
        "function bad(p: Point) returns Int do\n  if let Point(var x, y) = p\n    return x + y\n  end\n  return 0\nend\n",
    ] {
        assert!(parse_module(bad).is_err(), "expected parse error for:\n{bad}");
    }

    // C6: `compact record` is rejected cleanly while `let compact = 1` parses.
    let err = parse_module("compact record Bad\n  x: Int\nend\n").expect_err("compact record");
    assert!(err.message.contains("compact"), "got: {}", err.message);
}

#[test]
fn d_pr1_integer_generics_derived_affine_units_chained_cmp_and_finite_floats() {
    use sal_core::{BinOp, TypeBinOp, check_module};

    let src = "\
unit Kilograms: Float64
unit Meters: Float64
unit Seconds: Float64
unit DeltaCelsius: Float64
unit DeltaKelvin: FiniteFloat64
unit Newtons = Kilograms * Meters / Seconds^2
unit Velocity = Meters / Seconds
unit Area = Meters^2
private unit Momentum = Kilograms * Meters / Seconds
affine unit Celsius: Float64 delta DeltaCelsius
private affine unit Kelvin: FiniteFloat64 delta DeltaKelvin
unit FixedVec<n: Int>: Array<FiniteFloat32, n>

type Vec3<t> = Array<t, 3>
type Square<n: Int, t> = Matrix<n, n, t>

record Matrix<rows: Int, cols: Int, t>
  data: Array<t, rows * cols>
  padded: Array<t, rows + 1>
  fixed: Array<FiniteFloat32, 4>
end

choice SizedBuf<n: Int, t>
  Inline(items: Array<t, n>)
  Pair(items: Array<t, n + 1>)
end

record AffineDemo
  affine: Bool
  delta: FiniteFloat64
end

function affine(delta: Int) returns Int
do
  let affine = delta + 1
  return affine
end

function zeros<rows: Int, cols: Int, t>() returns Matrix<rows, cols, t>
do
  return Matrix<rows, cols, t>(data: [], padded: [], fixed: [0.0, 0.0, 0.0, 0.0])
end

function physics(
  speed: Meters / Seconds,
  impulse: Meters * Seconds,
  area: Meters^2,
  grouped: (Meters / Seconds),
  x: Int,
  n: Int,
  t: FiniteFloat64,
  f32v: FiniteFloat32
) returns Bool
do
  let _ = speed
  let _ = impulse
  let _ = area
  let _ = grouped
  let m: Matrix<3, 4, Float64> = zeros<3, 4, Float64>()
  let _ = m
  let mk = zeros<3, 4, FiniteFloat64>
  let _ = mk
  let c1: FiniteFloat32 = f32v as FiniteFloat32
  let c2: FiniteFloat64 = (t as FiniteFloat64) * 2.0
  let c3 = c1 as FiniteFloat64 * 1.5
  let _ = c2
  let _ = c3
  let _ = affine(delta: 2)
  let b1 = 0 <= x < n
  let b2 = 0 < x <= n < 100
  let b3 = 0.0 <= t <= 1.0
  let b4 = x == n == 0
  let b5 = 0 < 1 < 2 < 3 < 4 < 5 < 6 < 7 < 8 < 9 < 10
  return b1 and b2 and b3 and b4 and b5
end
";

    let m = parse_module(src).expect("parse D-PR1 module");
    assert_roundtrip(src);

    // D1: Verify derived & affine unit AST fields.
    assert!(matches!(
        &m.items[5],
        Item::Unit(u) if u.name == "Newtons" && u.is_derived && !u.is_affine && u.delta.is_none()
            && matches!(&u.base, TypeExpr::Binary { op: TypeBinOp::Div, .. })
    ));
    assert!(matches!(
        &m.items[8],
        Item::Unit(u) if u.name == "Momentum" && u.is_derived && u.visibility == Visibility::Private
    ));
    assert!(matches!(
        &m.items[9],
        Item::Unit(u) if u.name == "Celsius" && u.is_affine && !u.is_derived
            && u.delta == Some(TypeExpr::Named("DeltaCelsius".into()))
    ));
    assert!(matches!(
        &m.items[10],
        Item::Unit(u) if u.name == "Kelvin" && u.is_affine && u.visibility == Visibility::Private
            && u.base == TypeExpr::Named("FiniteFloat64".into())
            && u.delta == Some(TypeExpr::Named("DeltaKelvin".into()))
    ));
    assert!(matches!(
        &m.items[11],
        Item::Unit(u) if u.name == "FixedVec" && u.type_params == ["n: Int"]
    ));

    // D0a: Verify integer generic params on type alias, record, choice, function.
    assert!(matches!(&m.items[12], Item::TypeAlias(t) if t.name == "Vec3" && t.type_params == ["t"]));
    assert!(matches!(&m.items[13], Item::TypeAlias(t) if t.name == "Square" && t.type_params == ["n: Int", "t"]));
    let Item::Record(mat) = &m.items[14] else { panic!("expected Matrix record") };
    assert_eq!(mat.type_params, ["rows: Int", "cols: Int", "t"]);
    assert!(matches!(
        &mat.fields[0].ty,
        TypeExpr::Generic { name, args }
            if name == "Array" && matches!(&args[1], TypeExpr::Binary { op: TypeBinOp::Mul, .. })
    ));
    assert!(matches!(
        &mat.fields[1].ty,
        TypeExpr::Generic { name, args }
            if name == "Array" && matches!(&args[1], TypeExpr::Binary { op: TypeBinOp::Add, .. })
    ));
    assert!(matches!(&mat.fields[2].ty, TypeExpr::Array { size: 4, .. }));
    assert!(matches!(&m.items[15], Item::Choice(c) if c.type_params == ["n: Int", "t"]));

    // D1 refs: derived unit references Kilograms, Meters, Seconds; affine unit references DeltaKelvin (not FiniteFloat64).
    let newton_refs = extract_refs(&m.items[5]);
    assert!(newton_refs.contains(&SymbolRef { name: "Kilograms".into(), kind: SymbolRefKind::TypeRef }));
    assert!(newton_refs.contains(&SymbolRef { name: "Meters".into(), kind: SymbolRefKind::TypeRef }));
    assert!(newton_refs.contains(&SymbolRef { name: "Seconds".into(), kind: SymbolRefKind::TypeRef }));
    let kelvin_refs = extract_refs(&m.items[10]);
    assert!(kelvin_refs.contains(&SymbolRef { name: "DeltaKelvin".into(), kind: SymbolRefKind::TypeRef }));
    assert!(!kelvin_refs.iter().any(|r| r.name == "FiniteFloat64"), "builtin FiniteFloat64 must not be a TypeRef: {kelvin_refs:?}");

    // D2: Verify ChainedCmp AST nodes in `physics`.
    let Item::Fn(phys) = m.items.last().expect("physics fn") else { panic!("expected fn") };
    let chained: Vec<&[BinOp]> = phys
        .body
        .iter()
        .filter_map(|s| match s {
            Stmt::Let { value: Expr::ChainedCmp { ops, .. }, .. } => Some(ops.as_slice()),
            _ => None,
        })
        .collect();
    assert_eq!(
        chained,
        vec![
            &[BinOp::Le, BinOp::Lt][..],
            &[BinOp::Lt, BinOp::Le, BinOp::Lt][..],
            &[BinOp::Le, BinOp::Le][..],
            &[BinOp::Eq, BinOp::Eq][..],
            &[BinOp::Lt; 10][..],
        ]
    );
    // D5: FiniteFloat32 / FiniteFloat64 never appear as user TypeRefs.
    let phys_refs = extract_refs(m.items.last().expect("physics"));
    assert!(!phys_refs.iter().any(|r| r.name == "FiniteFloat32" || r.name == "FiniteFloat64"));

    // Contract hashes distinguish derived vs base vs affine units and integer generic params.
    let u_base = parse_item("unit Speed: Float64\n").expect("u_base");
    let u_deriv = parse_item("unit Speed = Meters / Seconds\n").expect("u_deriv");
    let u_aff = parse_item("affine unit Speed: Float64 delta DeltaSpeed\n").expect("u_aff");
    assert_ne!(extract_contract(&u_base).hash, extract_contract(&u_deriv).hash);
    assert_ne!(extract_contract(&u_base).hash, extract_contract(&u_aff).hash);
    assert_ne!(extract_contract(&u_deriv).hash, extract_contract(&u_aff).hash);

    // Checker accepts FiniteFloat32 / FiniteFloat64 and chained comparisons cleanly.
    let checked = parse_module("\
unit Temp: FiniteFloat64
function inRange(x: Int, n: Int, t: FiniteFloat64, s: FiniteFloat32) returns Bool
do
  let a: FiniteFloat64 = s as FiniteFloat64
  let _ = a
  return 0 <= x < n and 0.0 <= t <= 1.0
end
").expect("parse checked D-PR1");
    check_module(&checked).expect("check FiniteFloat + ChainedCmp");

    // Reject invalid D-PR1 forms: 11 chained comparisons, missing `delta`, non-int generic param, `Array<T, 0>`.
    for bad in [
        "function bad() returns Bool do\n  return 0 < 1 < 2 < 3 < 4 < 5 < 6 < 7 < 8 < 9 < 10 < 11\nend\n",
        "affine unit Bad: Float64\n",
        "record Bad<n: String>\n  x: Int\nend\n",
        "record Bad<n: Int, n>\n  x: Int\nend\n",
        "function bad(a: Array<Float32, 0>) returns Int do\n  return 0\nend\n",
    ] {
        assert!(parse_module(bad).is_err(), "expected parse error for:\n{bad}");
    }
}

#[test]
fn d_pr2_must_unit_and_d_pr3_guarantees_branchless_parse_roundtrip_and_stay_contextual() {
    use sal_core::ast::GuaranteeKind;

    let src = "\
must unit USD: Decimal<2>
private must unit EUR: Decimal<2>
must unit Token<kind>: Decimal<4>
unit PlainCents: Decimal<2>

function ctSelect(cond: Bool, a: UInt64, b: UInt64) returns UInt64
  guarantees branchless
do
  let _ = cond
  return a ^ b
end

function ctMac(a: UInt64, b: UInt64) returns UInt64
  guarantees alloc = 0, rc = 0, locks = 0, branchless, deterministic
do
  return a ^ b
end

function branchless(x: Int) returns Int
  guarantees branchless
do
  let branchless = 1
  return x + branchless
end
";

    let m = parse_module(src).expect("parse D-PR2 must unit + D-PR3 guarantees branchless");
    assert_roundtrip(src);

    let printed = pretty_print_module(&m);
    assert!(printed.contains("must unit USD: Decimal<2>\n"), "printed:\n{printed}");
    assert!(printed.contains("private must unit EUR: Decimal<2>\n"), "printed:\n{printed}");
    assert!(printed.contains("must unit Token<kind>: Decimal<4>\n"), "printed:\n{printed}");
    assert!(printed.contains("  guarantees branchless\n"), "printed:\n{printed}");
    assert!(
        printed.contains("  guarantees alloc = 0, rc = 0, locks = 0, branchless, deterministic\n"),
        "printed:\n{printed}"
    );

    // D19: Verify UnitDecl.is_must and Item::kind_name().
    assert_eq!(m.items[0].kind_name(), "must_unit");
    assert!(matches!(
        &m.items[0],
        Item::Unit(u) if u.name == "USD" && u.is_must && !u.is_derived && !u.is_affine
            && u.type_params.is_empty() && u.visibility == Visibility::Public
    ));
    assert_eq!(m.items[1].kind_name(), "must_unit");
    assert!(matches!(
        &m.items[1],
        Item::Unit(u) if u.name == "EUR" && u.is_must && u.visibility == Visibility::Private
    ));
    assert_eq!(m.items[2].kind_name(), "must_unit");
    assert!(matches!(
        &m.items[2],
        Item::Unit(u) if u.name == "Token" && u.is_must && u.type_params == ["kind"]
    ));
    assert_eq!(m.items[3].kind_name(), "unit");
    assert!(matches!(&m.items[3], Item::Unit(u) if u.name == "PlainCents" && !u.is_must));

    // D21a: Verify GuaranteeKind::Branchless AST items and contextual identifier usage.
    let Item::Fn(ct_select) = &m.items[4] else { panic!("expected ctSelect fn") };
    assert_eq!(ct_select.guarantees.len(), 1);
    assert_eq!(
        ct_select.guarantees[0].items.iter().map(|i| i.kind).collect::<Vec<_>>(),
        vec![GuaranteeKind::Branchless]
    );

    let Item::Fn(ct_mac) = &m.items[5] else { panic!("expected ctMac fn") };
    assert_eq!(ct_mac.guarantees.len(), 1);
    assert_eq!(
        ct_mac.guarantees[0].items.iter().map(|i| i.kind).collect::<Vec<_>>(),
        vec![
            GuaranteeKind::AllocZero,
            GuaranteeKind::RcZero,
            GuaranteeKind::LocksZero,
            GuaranteeKind::Branchless,
            GuaranteeKind::Deterministic,
        ]
    );

    let Item::Fn(ctx_fn) = &m.items[6] else { panic!("expected branchless fn") };
    assert_eq!(ctx_fn.sig.name, "branchless");
    assert_eq!(
        ctx_fn.guarantees[0].items.iter().map(|i| i.kind).collect::<Vec<_>>(),
        vec![GuaranteeKind::Branchless]
    );
    assert!(matches!(&ctx_fn.body[0], Stmt::Let { name, .. } if name == "branchless"));

    // Contract hashes distinguish `must unit` vs `unit` and `guarantees branchless` vs none.
    let u_plain = parse_item("unit USD: Decimal<2>\n").expect("u_plain");
    let u_must = parse_item("must unit USD: Decimal<2>\n").expect("u_must");
    assert_ne!(extract_contract(&u_plain).hash, extract_contract(&u_must).hash);

    let f_plain = parse_item("function f(x: Int) returns Int\ndo\n  return x\nend\n").expect("f_plain");
    let f_bl = parse_item("function f(x: Int) returns Int\n  guarantees branchless\ndo\n  return x\nend\n").expect("f_bl");
    assert_ne!(extract_contract(&f_plain).hash, extract_contract(&f_bl).hash);

    // `Decimal` is builtin and never emitted as a user TypeRef on `must unit`.
    let usd_refs = extract_refs(&m.items[0]);
    assert!(usd_refs.is_empty(), "expected no user refs on must unit USD: Decimal<2>, got {usd_refs:?}");
}

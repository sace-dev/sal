use sace_engine::{CompatClass, LanguageAdapter};
use sal_core::{SymbolRef, SymbolRefKind, parse_item};
use sal_sace::{SalAdapter, symbol_refs};

#[test]
fn adapter_gpu_layout_and_shader_stages_index_compat_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
gpu_layout align(16) record Uniforms
  scale: Float32
end

gpu compute(workgroup = (64, 1, 1)) function sim_step(u: Uniforms) returns Unit
do
  return
end

gpu vertex function vs_main(u: Uniforms) returns Float32
do
  return u.scale
end

private gpu fragment function fs_main(u: Uniforms) returns Float32
do
  return u.scale
end
";
    let snap = SalAdapter::import_source("shaders.sal", src).expect("import gpu source");
    let names: Vec<String> = snap.live_symbols().map(|(_, sv)| sv.display_name.clone()).collect();
    assert!(names.contains(&"Uniforms".to_string()));
    assert!(names.contains(&"sim_step".to_string()));
    assert!(names.contains(&"vs_main".to_string()));
    assert!(names.contains(&"fs_main".to_string()));

    let c_plain = adapter.parse_symbol("record U\n  x: Float32\nend\n").unwrap().contract.unwrap();
    let c_gpu = adapter.parse_symbol("gpu_layout record U\n  x: Float32\nend\n").unwrap().contract.unwrap();
    assert_eq!(adapter.classify_compat(&c_plain, &c_gpu), CompatClass::Breaking);

    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "Uniforms", "GpuUniforms", true)
        .expect("rename Uniforms");
    assert_eq!(count, 4, "renamed:\n{renamed}");
    assert!(renamed.contains("gpu_layout align(16) record GpuUniforms\n"));
    assert!(renamed.contains("gpu compute(workgroup = (64, 1, 1)) function sim_step(u: GpuUniforms)"));
    assert!(renamed.contains("gpu vertex function vs_main(u: GpuUniforms)"));
    assert!(renamed.contains("private gpu fragment function fs_main(u: GpuUniforms)"));

    let (renamed_fn, count_fn) = adapter
        .rename_symbol_body("sal", src, "sim_step", "advance_sim", true)
        .expect("rename sim_step");
    assert_eq!(count_fn, 1, "renamed:\n{renamed_fn}");
    assert!(renamed_fn.contains("gpu compute(workgroup = (64, 1, 1)) function advance_sim("));
}

#[test]
fn adapter_const_default_params_and_punning_index_refs_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
record Vec2
  x: Int
  y: Int
end

const ZERO: Vec2 = Vec2(x: 0, y: 0)
private const limit = 42

function build(x: Int = 0, fallback: Vec2 = Vec2(x: 1, y: 2)) returns Vec2
do
  return Vec2(x:, y: fallback.y)
end
";
    let snap = SalAdapter::import_source("consts.sal", src).expect("import consts");
    let names: Vec<String> = snap.live_symbols().map(|(_, sv)| sv.display_name.clone()).collect();
    assert!(names.contains(&"ZERO".to_string()));
    assert!(names.contains(&"limit".to_string()));
    assert!(names.contains(&"build".to_string()));
    assert_eq!(snap.symbols.get("sal:value:ZERO").expect("ZERO").kind, "const");

    let c_item = parse_item("const ZERO: Vec2 = make_zero()\n").expect("parse const");
    let c_refs = symbol_refs(&c_item);
    assert!(c_refs.contains(&SymbolRef { name: "Vec2".into(), kind: SymbolRefKind::TypeRef }));
    assert!(c_refs.contains(&SymbolRef { name: "make_zero".into(), kind: SymbolRefKind::Calls }));

    let f_item = parse_item("function f(v: Vec2 = make_zero()) returns Vec2\ndo\n  return v\nend\n").expect("parse default fn");
    let f_refs = symbol_refs(&f_item);
    assert!(f_refs.contains(&SymbolRef { name: "make_zero".into(), kind: SymbolRefKind::Calls }));

    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "Vec2", "Point2", true)
        .expect("rename Vec2");
    assert_eq!(count, 7, "renamed:\n{renamed}");
    assert!(renamed.contains("const ZERO: Point2 = Point2(x: 0, y: 0)"));
    assert!(renamed.contains("fallback: Point2 = Point2(x: 1, y: 2)"));
    assert!(renamed.contains("return Point2(x:, y: fallback.y)"));

    let (r_const, c_const) = adapter
        .rename_symbol_body("sal", src, "ZERO", "ORIGIN", true)
        .expect("rename ZERO");
    assert_eq!(c_const, 1, "renamed:\n{r_const}");
    assert!(r_const.contains("const ORIGIN: Vec2 = Vec2(x: 0, y: 0)"));
}

#[test]
fn adapter_fn_type_contracts_refs_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
record Score
  n: Int
end

function valid_score(s: Score) returns Bool
do
  return s.n >= 0
end

function apply_score(cb: Fn(s: Score) returns Score requires valid_score(s) ensures valid_score(result), v: Score) returns Score
do
  return cb(v)
end
";
    let snap = SalAdapter::import_source("fn_contracts.sal", src).expect("import fn_contracts");
    let sym = snap.symbols.get("sal:value:apply_score").expect("apply_score");
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:valid_score"), "refs: {:?}", sym.refs);
    assert!(sym.refs.iter().any(|e| e.to == "sal:type:Score"), "refs: {:?}", sym.refs);

    let (r_fn, c_fn) = adapter
        .rename_symbol_body("sal", src, "valid_score", "check_score", true)
        .expect("rename valid_score");
    assert_eq!(c_fn, 3, "renamed:\n{r_fn}");
    assert!(r_fn.contains("requires check_score(s) ensures check_score(result)"));

    let (r_ty, c_ty) = adapter
        .rename_symbol_body("sal", src, "Score", "Rating", true)
        .expect("rename Score");
    assert_eq!(c_ty, 6, "renamed:\n{r_ty}");
    assert!(r_ty.contains("cb: Fn(s: Rating) returns Rating requires valid_score(s)"));
}

#[test]
fn adapter_upgraded_case_patterns_refs_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
choice Inner
  Leaf(v: Int)
  Empty
end

choice Outer
  Boxed(inner: Inner)
end

function check_ok(n: Int) returns Bool
do
  return n > 0
end

function inspect(o: Outer) returns Int
do
  match o
    case Boxed(Leaf(n)) if check_ok(n)
      if check_ok(n)
        return n
      end
      return 0
    case Boxed(Leaf(0..=9)) | Boxed(Empty)
      return 1
    else
      return 2
  end
end

function after_match() returns Int
do
  return 7
end
";
    let snap = SalAdapter::import_source("patterns.sal", src).expect("import patterns");
    let sym = snap.symbols.get("sal:value:inspect").expect("inspect");
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:check_ok"), "refs: {:?}", sym.refs);
    assert!(sym.refs.iter().any(|e| e.to == "sal:type:Inner"), "refs: {:?}", sym.refs);

    // Renaming check_ok must update BOTH the guard call AND the body call,
    // without corrupting block_depth so `after_match` stays intact!
    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "check_ok", "is_positive", true)
        .expect("rename check_ok");
    assert_eq!(count, 3, "renamed:\n{renamed}");
    assert!(renamed.contains("case Boxed(Leaf(n)) if is_positive(n)"));
    assert!(renamed.contains("if is_positive(n)"));

    let (r_after, c_after) = adapter
        .rename_symbol_body("sal", src, "after_match", "trailing_fn", true)
        .expect("rename after_match");
    assert_eq!(c_after, 1, "renamed:\n{r_after}");
    assert!(r_after.contains("function trailing_fn()"));
}

#[test]
fn adapter_phase2_if_let_refs_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
choice BoxedOpt
  EmptyOpt
  FullOpt(v: Int)
end

function transform(n: Int) returns Int
do
  return n * 2
end

function unpack(a: BoxedOpt, b: BoxedOpt) returns Int
do
  if let FullOpt(x) = a
    let _ = transform(x)
  else if let FullOpt(y) = b
    let _ = transform(y)
  end
  let res = if let FullOpt(z) = a
    transform(z)
  else
    0
  end
  return res
end

function trailing_after_if_let() returns Int
do
  return 9
end
";
    let snap = SalAdapter::import_source("if_let.sal", src).expect("import if_let");
    let sym = snap.symbols.get("sal:value:unpack").expect("unpack");
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:transform"), "refs: {:?}", sym.refs);
    assert!(sym.refs.iter().any(|e| e.to == "sal:type:BoxedOpt"), "refs: {:?}", sym.refs);

    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "transform", "double_val", true)
        .expect("rename transform");
    assert_eq!(count, 4, "renamed:\n{renamed}");
    assert!(renamed.contains("double_val(x)"));
    assert!(renamed.contains("double_val(y)"));
    assert!(renamed.contains("double_val(z)"));

    let (r_tail, c_tail) = adapter
        .rename_symbol_body("sal", src, "trailing_after_if_let", "after_fn", true)
        .expect("rename trailing");
    assert_eq!(c_tail, 1, "renamed:\n{r_tail}");
    assert!(r_tail.contains("function after_fn()"));
}

#[test]
fn adapter_extern_link_name_and_os_targets_index_and_rename() {
    let adapter = SalAdapter::new();
    let body = "\
extern \"objc_msgSend\" function msgSend0(target: UInt64, sel: UInt64) returns UInt64 effects [ffi]
unsafe extern \"raw_sym\" function rawCall(x: UInt64) returns UInt64 effects [ffi]
function dispatch(t: UInt64, s: UInt64) returns UInt64 effects [ffi]
default
  return 0
target(darwin)
  return msgSend0(t, s)
target(linux)
  return rawCall(t)
target(windows)
  return 1
target(ios)
  return msgSend0(t, s)
target(android)
  return 2
end
";
    let snap = SalAdapter::import_source("platform.sal", body).expect("import extern+os source");
    let names: Vec<String> = snap.live_symbols().map(|(_, sv)| sv.display_name.clone()).collect();
    assert!(names.contains(&"msgSend0".to_string()));
    assert!(names.contains(&"rawCall".to_string()));
    assert!(names.contains(&"dispatch".to_string()));

    let (renamed, count) = adapter
        .rename_symbol_body("sal", body, "msgSend0", "objcMsgSend0", true)
        .expect("rename extern link_name function");
    assert_eq!(count, 3, "expected decl + 2 calls renamed:\n{renamed}");
    assert!(renamed.contains("extern \"objc_msgSend\" function objcMsgSend0("), "{renamed}");
    assert!(renamed.contains("target(darwin)\n  return objcMsgSend0(t, s)"), "{renamed}");
    assert!(renamed.contains("target(ios)\n  return objcMsgSend0(t, s)"), "{renamed}");
}

#[test]
fn adapter_wasi_embedded_and_gpu_target_overrides_import_validate_and_rename() {
    let adapter = SalAdapter::new();
    let src = "\
function helperWasi(x: Int32) returns Int32
do
  return x + 1
end

function helperEmbedded(x: Int32) returns Int32
do
  return x + 2
end

function helperSpirv(x: Int32) returns Int32
do
  return x + 3
end

function kernel(x: Int32) returns Int32
default
  return x
target(wasi)
  return helperWasi(x)
target(embedded)
  return helperEmbedded(x)
target(spirv)
  return helperSpirv(x)
target(msl)
  return x + 4
target(hlsl)
  return x + 5
target(cuda)
  return x + 6
end
";
    let snap = SalAdapter::import_source("targets_ext.sal", src).expect("import extended targets");
    let all: std::collections::BTreeSet<String> = snap.live_symbols().map(|(id, _)| id.clone()).collect();
    adapter.validate_scoped(&snap, &all).expect("validate extended target overrides");

    let sym = snap.symbols.get("sal:value:kernel").expect("kernel symbol");
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:helperWasi"), "refs: {:?}", sym.refs);
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:helperEmbedded"), "refs: {:?}", sym.refs);
    assert!(sym.refs.iter().any(|e| e.to == "sal:value:helperSpirv"), "refs: {:?}", sym.refs);

    let (renamed, count) = adapter
        .rename_symbol_body("sal", src, "helperSpirv", "gpuSpirv", true)
        .expect("rename helperSpirv");
    assert_eq!(count, 2, "expected decl + target(spirv) call renamed:\n{renamed}");
    assert!(renamed.contains("target(spirv)\n  return gpuSpirv(x)"), "{renamed}");
}

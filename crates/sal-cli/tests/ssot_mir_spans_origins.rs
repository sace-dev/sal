//! SSOT wave 2B: lowering records who made every function and choice (`MirFnOrigin`,
//! `MirChoiceOrigin`) and each function's export `MirLinkage` once, and statement source spans
//! come from that same single lowering. Backends read the typed fields, never a `__sal_*`
//! prefix: a user `function __sal_foo` is exported, a user `choice __sal_opt_custom` is an
//! ordinary choice, synthesized helpers are never WASM exports, and `-g` lines survive
//! `--proofs` clones and scope-release statements.

use sal_codegen::emit::{LeanEmitOptions, emit_lean_from_module};
use sal_codegen::llvm::emit_module_llvm_ir_with;
use sal_codegen::mir::ffi_abi::{FfiRet, ffi_ret};
use sal_codegen::mir::{MirChoiceOrigin, MirFnOrigin, MirLinkage, MirModule, MirType};
use sal_codegen::wasm::compile_module_wasm_for_entries;
use sal_codegen::{LlvmBuildOptions, aot::compile_module_object_for_entries, lower_module_to_mir};
use sal_core::ast::Module;
use sal_core::{check_module, parse_module};
use sal_mir::debug_map::DebugSources;
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::lower_module_to_fir;
use sal_prop::{PropValue, format_sal_literal};
use std::collections::BTreeSet;

fn checked(src: &str) -> Module {
    let module = parse_module(src).unwrap_or_else(|e| panic!("parse: {e}\n{src}"));
    check_module(&module).unwrap_or_else(|e| panic!("check: {e:?}\n{src}"));
    module
}

fn mir(module: &Module) -> MirModule {
    lower_module_to_mir(module, None).unwrap_or_else(|e| panic!("lower: {e}"))
}

fn options(entries: Option<&[&str]>) -> LlvmBuildOptions {
    LlvmBuildOptions { entries: entries.map(|e| e.iter().map(|s| (*s).to_string()).collect()), ..LlvmBuildOptions::default() }
}

fn llvm_ir(module: &Module, opts: &LlvmBuildOptions) -> String {
    emit_module_llvm_ir_with(module, opts).unwrap_or_else(|e| panic!("LLVM IR: {e}")).0
}

/// The body of the LLVM definition of `name` (its `define` line through the closing `}`).
fn fn_ir<'a>(ir: &'a str, name: &str) -> &'a str {
    let (quoted, plain) = (format!("@\"{name}\"("), format!("@{name}("));
    let start = ir
        .match_indices("define ")
        .map(|(at, _)| at)
        .find(|&at| ir[at..].lines().next().is_some_and(|l| l.contains(&quoted) || l.contains(&plain)))
        .unwrap_or_else(|| panic!("no definition of `{name}` in\n{ir}"));
    let end = ir[start..].find("\n}").map_or(ir.len(), |e| start + e + 2);
    &ir[start..end]
}

const USER_SAL_FN: &str = "\
function __sal_foo(x: Int) returns Int
  return x + 1
end
function twice(x: Int) returns Int
  return __sal_foo(__sal_foo(x))
end
";

#[test]
fn a_user_function_named_like_a_helper_is_exported_everywhere() {
    let module = checked(USER_SAL_FN);
    let lowered = mir(&module);
    let foo = lowered.functions.iter().find(|f| f.name == "__sal_foo").expect("`__sal_foo` lowered");
    assert_eq!((&foo.origin, foo.linkage), (&MirFnOrigin::User, MirLinkage::Export));
    for entries in [None, Some(&["__sal_foo"][..])] {
        let ir = llvm_ir(&module, &options(entries));
        let head = fn_ir(&ir, "__sal_foo").lines().next().unwrap_or_default();
        assert!(!head.contains(" internal "), "{entries:?}: `__sal_foo` must stay a global:\n{head}");
        let aot = compile_module_object_for_entries(&module, entries).unwrap_or_else(|e| panic!("AOT: {e}"));
        assert!(aot.exports.iter().any(|e| e == "__sal_foo"), "{entries:?}: AOT exports {:?}", aot.exports);
        let wasm = compile_module_wasm_for_entries(&module, entries).unwrap_or_else(|e| panic!("WASM: {e}"));
        assert!(wasm.exports.iter().any(|e| e == "__sal_foo"), "{entries:?}: WASM exports {:?}", wasm.exports);
    }
    // A user function that is not an `--entry` root is internal, whatever its name.
    let ir = llvm_ir(&module, &options(Some(&["twice"])));
    assert!(fn_ir(&ir, "__sal_foo").starts_with("define internal"), "{ir}");
    let wasm = compile_module_wasm_for_entries(&module, Some(&["twice"])).unwrap_or_else(|e| panic!("WASM: {e}"));
    assert_eq!(wasm.exports, ["twice"]);
}

const USER_OPT_CHOICE: &str = "\
choice __sal_opt_custom
  A(v: Bool)
  B
end
function pick(b: Bool) returns __sal_opt_custom
  if b
    return A(v: b)
  end
  return B
end
function maybe(b: Bool) returns Option<Bool>
  if b
    return Some(b)
  end
  return None
end
";

#[test]
fn a_user_choice_named_like_option_stays_a_user_choice() {
    let module = checked(USER_OPT_CHOICE);
    let lowered = mir(&module);
    let custom = lowered.choices.get("__sal_opt_custom").expect("user choice lowered");
    assert_eq!(custom.origin, MirChoiceOrigin::User);
    let builtin = lowered.choices.values().find(|c| c.name != "__sal_opt_custom" && c.name.starts_with("__sal_opt_"));
    assert_eq!(builtin.map(|c| c.origin), Some(MirChoiceOrigin::Option), "`Option<Bool>` instance");
    // FFI: a user choice is passed through `sret`, never as an `Option` status.
    assert_eq!(ffi_ret(&lowered, &MirType::Choice("__sal_opt_custom".into())), FfiRet::Sret);
    // Lean: the user choice is an `inductive` of its own, not `Option`.
    let lean = emit_lean_from_module(&module, None, &LeanEmitOptions::default()).unwrap_or_else(|e| panic!("Lean: {e}"));
    assert!(lean.source.contains("__sal_opt_custom") && lean.source.contains("inductive"), "{}", lean.source);
    // Generated law inputs: a user variant keeps its named fields; a built-in `Some` is positional.
    let user = PropValue::Choice("__sal_opt_custom".into(), "A".into(), 0, vec![("v".into(), PropValue::Bool(true))]);
    assert_eq!(format_sal_literal(&user), "A(v: true)");
    let some = PropValue::Choice("__sal_opt_Bool".into(), "__sal_opt_Bool__Some".into(), 1, vec![("value".into(), PropValue::Bool(true))]);
    assert_eq!(format_sal_literal(&some), "Some(true)");
}

const HELPERS_SAL: &str = "\
record PtA
  x: Int
  y: Int
end

function aEntry(n: Int) returns Int effects none
do
  let p = PtA(x: n, y: 2)
  let q = PtA(x: n, y: 2)
  let bump = function(v: Int) returns Int do
    return v + 1
  end
  let mut same = 0
  if p == q
    same = 1
  end
  return max(n, 3) + min(n, 1) + bump(n) + same
end
";

#[test]
fn wasm_never_exports_synthesized_helpers() {
    let module = checked(HELPERS_SAL);
    let lowered = mir(&module);
    let helpers: Vec<_> = lowered.functions.iter().filter(|f| f.name.starts_with("__sal_")).collect();
    assert!(helpers.iter().any(|f| f.name.starts_with("__sal_closure_")), "a lifted closure");
    assert!(helpers.iter().any(|f| f.name.starts_with("__sal_eq_")), "a structural `==` helper");
    assert!(helpers.iter().all(|f| f.origin == MirFnOrigin::Synth && f.linkage == MirLinkage::Internal));
    for entries in [None, Some(&["aEntry"][..])] {
        let wasm = compile_module_wasm_for_entries(&module, entries).unwrap_or_else(|e| panic!("WASM: {e}"));
        assert_eq!(wasm.exports, ["aEntry"], "{entries:?}");
        let named = ["__sal_closure_", "__sal_eq_", "__sal_max_", "__sal_min_"].into_iter().find(|h| wasm.js_loader.contains(h));
        assert_eq!(named, None, "{entries:?}: loader names a helper:\n{}", wasm.js_loader);
    }
}

/// `!DILocation` lines attached to the instructions of `name`.
fn dwarf_lines(ir: &str, name: &str) -> BTreeSet<u32> {
    let ids: BTreeSet<&str> = fn_ir(ir, name)
        .lines()
        .skip(1)
        .filter_map(|l| l.split_once("!dbg ").map(|(_, id)| id.split([',', ' ']).next().unwrap_or_default()))
        .collect();
    ir.lines()
        .filter_map(|l| l.split_once(" = ").filter(|(id, _)| ids.contains(id)).map(|(_, node)| node))
        .filter_map(|node| node.split_once("DILocation(line: ")?.1.split(',').next()?.parse().ok())
        .collect()
}

fn debug_options(file: &str, entries: Option<&[&str]>) -> LlvmBuildOptions {
    LlvmBuildOptions { debug: Some(DebugSources { starts: [(1, file.to_string())].into() }), ..options(entries) }
}

/// `need` keeps `requires x >= 0` for `bad`; `good`'s certified call uses `need$proved`.
const PROVED_SAL: &str = "function need(x: Int) returns Int\n  requires x >= 0\n  let y = x - 1\n  return y * 2\nend\n\
function good(n: Int) returns Int\n  if n < 0\n    return 0\n  end\n  return need(n)\nend\n\
function bad(n: Int) returns Int\n  return need(n)\nend\n";

#[test]
fn proofs_clones_keep_statement_lines_under_g() {
    let module = checked(PROVED_SAL);
    let fir = lower_module_to_fir(&module, None).expect("fir");
    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let sites = f.sites.iter().filter(|s| !(f.name == "bad" && s.kind == sal_mir::fir::SiteKind::Requires));
        facts.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites: sites.map(|s| (s.id, FactTrust::Certified)).collect() });
    }
    let opts = LlvmBuildOptions { proved_facts: Some(facts), ..debug_options("p.sal", Some(&["good", "bad"])) };
    let ir = llvm_ir(&module, &opts);
    assert!(fn_ir(&ir, "good").contains("@\"need$proved\"("), "{ir}");
    let clone = dwarf_lines(&ir, "need$proved");
    assert!(clone.contains(&3) && clone.contains(&4), "`need$proved` lost its statement lines: {clone:?}\n{ir}");
    let body = if ir.contains("@\".sal.body.need\"(") { ".sal.body.need" } else { "need" };
    let need = dwarf_lines(&ir, body);
    assert!(need.contains(&3) && need.contains(&4), "`need`: {need:?}");
}

/// Scope-exit releases (an overwritten local, a hoisted `stringConcat`, a block exit) add
/// statements after lowering numbered the body.
const RELEASE_SAL: &str = "\
function overwrite(a: Int, b: Int) returns Int effects [alloc]
  var xs: List<Int> = listNew()
  listPush(xs, a)
  xs = listNew()
  let c = a + b
  return c + listLength(xs)
end
function hoisted(a: Int, b: Int) returns Int effects [alloc]
  let n = stringLength(stringConcat(\"x\", \"y\"))
  let c = a + b
  return c + n
end
function blockExit(a: Int, b: Int) returns Int effects [alloc]
  if a > 0
    let ys: List<Int> = listNew()
    listPush(ys, a)
  end
  let c = a + b
  return c
end
";

#[test]
fn g_lines_stay_exact_across_scope_releases() {
    let module = checked(RELEASE_SAL);
    let ir = llvm_ir(&module, &debug_options("rel.sal", None));
    for (name, trap, lines) in [("overwrite", "overwrite@rel.sal:5:3: overflow", &[2, 3, 4, 5, 6][..]), ("hoisted", "hoisted@rel.sal:10:3: overflow", &[9, 10, 11]), ("blockExit", "blockExit@rel.sal:18:3: overflow", &[14, 15, 16, 18, 19])] {
        assert!(ir.contains(trap), "`{name}` must locate its overflow at `{trap}`:\n{}", fn_ir(&ir, name));
        let got = dwarf_lines(&ir, name);
        assert!(lines.iter().all(|l| got.contains(l)), "`{name}`: want lines {lines:?}, got {got:?}");
        assert!(got.iter().all(|l| (1..=21).contains(l)), "`{name}`: stray line in {got:?}");
    }
}

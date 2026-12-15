//! Compact (naturally aligned) aggregate layout pinned across every native backend: the
//! Cranelift JIT, Cranelift AOT, LLVM (`-O3` with `--entry` so helpers return small aggregates
//! by SSA, `-Oz` without), and WebAssembly. Each case stresses one way a 1-byte `Bool`, a
//! 1 / 2-byte choice tag, or a sub-word aggregate can clobber or misread a neighbour: `edit`
//! of a `Bool` field, `arraySet` on `Array<Bool, N>`, sub-records at odd offsets, a 300-variant
//! choice (2-byte tag), `Array<Option<Bool>, N>`, `Own` boxes of 3-byte records, `Bool` slices,
//! `Decimal` payloads kept alive through `sret`, owning choices, and nested policy choices.

mod common;

use common::native::{NativeOutcome, c_harness, cached_runtime_staticlib, link_object, parse_native_output, run_native_case};
use common::{TempDir, check_sal, compile_and_link_aot, lock_and_reset, node_available, run_aot_case};
use sal_core::ast::Module;
use sal_core::numeric::IntWidth;
use sal_mir::mir::{MirType, lower_module_to_mir};
use sal_native::llvm::find_clang;
use sal_native::runtime::sal_rt_live_allocations;
use sal_native::wasm::run_wasm_with_runtime;
use std::fmt::Write as _;
use sal_native::{
    JitError, LlvmBuildOptions, LlvmOptLevel, compile_module_llvm_object, compile_module_native, compile_module_wasm, emit_module_llvm_ir,
};

/// Expected outcome of one case (`None` = trap).
type Case = (&'static str, &'static [i64], Option<i64>);

const TYPES_SAL: &str = "\
record Flags\n  a: Bool\n  b: Bool\n  c: Bool\n  n: Int\nend\n\
record Bits3\n  rd: Bool\n  wr: Bool\n  ad: Bool\nend\n\
record Holder\n  tag: Bool\n  bits: Bits3\n  pad: Bool\n  more: Bits3\nend\n\
choice FieldPolicy\n  Unset\n  Fixed(on: Bool)\n  Bits(bits: Bits3)\nend\n\
choice PolicyFold\n  NoFold\n  SomeFold(p: FieldPolicy)\nend\n\
choice Amount\n  Nothing\n  Exact(d: Decimal)\nend\n\
function bit(b: Bool) returns Int\n  if b\n    return 1\n  end\n  return 0\nend\n\
function bits3(b: Bits3) returns Int\n  return bit(b.rd) * 100 + bit(b.wr) * 10 + bit(b.ad)\nend\n\
function flip(edit b: Bool)\n  b = not b\nend\n";

const FIELDS_SAL: &str = "\
function editField(k: Int) returns Int\n\
  var f = Flags(a: k > 0, b: false, c: k > 1, n: k)\n  flip(edit f.b)\n  flip(edit f.b)\n  flip(edit f.b)\n\
  return bit(f.a) * 1000 + bit(f.b) * 100 + bit(f.c) * 10 + f.n\nend\n\
function boolArray(i: Int) returns Int\n\
  var xs: Array<Bool, 5> = [true, false, true, false, true]\n  let prev = if i >= 0 and i < 5\n    arrayGet(xs, i)\n  else\n    false\n  end\n  arraySet(edit xs, i, not prev)\n\
  var acc = 0\n  for j in 0..5\n    acc = acc * 10 + bit(arrayGet(xs, j))\n  end\n  return acc\nend\n\
function mkBits(k: Int) returns Bits3\n  return Bits3(rd: k > 0, wr: false, ad: true)\nend\n\
function subRecord(k: Int) returns Int\n\
  var h = Holder(tag: true, bits: mkBits(k), pad: true, more: Bits3(rd: false, wr: false, ad: false))\n\
  h.more = h.bits\n  let copy = h.more\n  h.bits = Bits3(rd: false, wr: true, ad: false)\n\
  return bit(h.tag) * 100000000 + bits3(h.bits) * 100000 + bit(h.pad) * 10000 + bits3(copy) * 10 + bit(h.more.ad)\nend\n\
function pickFlag(k: Int) returns Option<Bool>\n  if k > 0\n    return Some(k > 1)\n  end\n  return None\nend\n\
function optArray(i: Int) returns Int\n\
  var xs: Array<Option<Bool>, 3> = [Some(true), None, Some(false)]\n  arraySet(edit xs, i, pickFlag(i))\n\
  var acc = 0\n  for j in 0..3\n    let v = match arrayGet(xs, j)\n      case Some(b)\n        1 + bit(b)\n      case None\n        0\n    end\n\
    acc = acc * 10 + v\n  end\n  return acc\nend\n\
function boolSlices(a: Int, b: Int) returns Int\n\
  let arr: Array<Bool, 6> = [true, false, true, true, false, true]\n  let t = subSlice(asSlice(arr), a, b)\n\
  var acc = sliceLength(t)\n  for i in 0..sliceLength(t)\n    acc = acc * 10 + bit(sliceGet(t, i))\n  end\n  return acc\nend\n";

const CHOICES_SAL: &str = "\
function mkAmount(k: Int) returns Amount\n\
  let base: Decimal = 1.25\n  let extra: Decimal = k as Decimal\n  if k < 0\n    return Nothing\n  end\n  return Exact(d: base + extra)\nend\n\
function amountCents(k: Int) returns Int\n\
  return match mkAmount(k)\n    case Exact(d)\n      (d * 100.0) as Int\n    case Nothing\n      -1\n  end\nend\n\
function check(k: Int) returns Result<Int, Bool>\n  if k > 100\n    return Err(k > 200)\n  end\n  return Ok(k * 2)\nend\n\
function policyFor(k: Int) returns FieldPolicy\n\
  if k == 0\n    return Unset\n  end\n  if k == 1\n    return Fixed(on: true)\n  end\n\
  return Bits(bits: Bits3(rd: k > 2, wr: k > 3, ad: k > 4))\nend\n\
function foldFor(k: Int) returns PolicyFold\n  if k < 0\n    return NoFold\n  end\n  return SomeFold(p: policyFor(k))\nend\n\
function policyCode(p: FieldPolicy) returns Int\n\
  return match p\n    case Unset\n      7\n    case Fixed(on)\n      8 + bit(on)\n    case Bits(bits)\n      bits3(bits)\n  end\nend\n\
function resultAndFold(k: Int) returns Int\n\
  let r = match check(k)\n    case Ok(v)\n      v\n    case Err(big)\n      -1 - bit(big)\n  end\n\
  let f = match foldFor(k)\n    case NoFold\n      0\n    case SomeFold(p)\n      policyCode(p) + 1000\n  end\n\
  return r * 10000 + f\nend\n";

const OWN_SAL: &str = "\
extern function sal_rt_live_allocations() returns Int\n\
choice Slot\n  Vacant\n  Taken(b: Own<Bits3>, mark: Bool)\nend\n\
function ownBits(k: Int) returns Int effects [alloc]\n\
  let b = own(Bits3(rd: k > 0, wr: k > 1, ad: true))\n  let peek = unbox(b)\n  let copy = b\n\
  let taken = unbox(take b)\n  return bits3(peek) * 1000000 + bits3(unbox(copy)) * 1000 + bits3(taken)\nend\n\
function slotUse(k: Int) returns Int effects [alloc]\n\
  var s = Taken(b: own(Bits3(rd: true, wr: k > 0, ad: false)), mark: k > 1)\n\
  let v = match s\n    case Taken(b, mark)\n      bits3(unbox(b)) * 10 + bit(mark)\n    case Vacant\n      -1\n  end\n\
  s = Vacant\n  return v\nend\n\
function ownLeaks(k: Int) returns Int effects [alloc]\n\
  let v = ownBits(k) + slotUse(k)\n  return v * 100 + sal_rt_live_allocations()\nend\n";

/// A 300-variant choice: tags up to 299 need a 2-byte tag.
fn big_choice_sal() -> String {
    let mut out = String::from("choice Big\n");
    for i in 0..300 {
        match i {
            256 => out.push_str("  V256(flag: Bool)\n"),
            299 => out.push_str("  V299(x: Int)\n"),
            _ => {
                let _ = writeln!(out, "  V{i}");
            }
        }
    }
    out.push_str(
        "end\n\
         function pickBig(k: Int) returns Big\n  if k == 0\n    return V0\n  end\n  if k == 1\n    return V256(flag: true)\n  end\n  return V299(x: k)\nend\n\
         function bigMatch(k: Int) returns Int\n\
         \x20 return match pickBig(k)\n    case V299(x)\n      x * 10\n    case V256(flag)\n      bit(flag) + 7\n    case V0\n      -1\n    else\n      -2\n  end\nend\n",
    );
    out
}

fn common_src() -> String {
    format!("{TYPES_SAL}{FIELDS_SAL}{CHOICES_SAL}{}", big_choice_sal())
}

const COMMON_CASES: &[Case] = &[
    ("editField", &[2], Some(1112)), ("editField", &[0], Some(100)), ("editField", &[1], Some(1101)),
    ("boolArray", &[1], Some(11101)), ("boolArray", &[4], Some(10100)), ("boolArray", &[5], None),
    ("subRecord", &[1], Some(101_011_011)), ("subRecord", &[0], Some(101_010_011)),
    ("bigMatch", &[5], Some(50)), ("bigMatch", &[1], Some(8)), ("bigMatch", &[0], Some(-1)),
    ("optArray", &[1], Some(211)), ("optArray", &[0], Some(1)), ("optArray", &[2], Some(202)),
    ("boolSlices", &[1, 4], Some(3011)), ("boolSlices", &[2, 6], Some(41101)), ("boolSlices", &[0, 7], None),
    ("amountCents", &[2], Some(325)), ("amountCents", &[-1], Some(-1)),
    ("resultAndFold", &[3], Some(61100)), ("resultAndFold", &[5], Some(101_111)), ("resultAndFold", &[-1], Some(-20000)),
    ("resultAndFold", &[1], Some(21009)), ("resultAndFold", &[0], Some(1007)), ("resultAndFold", &[250], Some(-18889)),
    ("resultAndFold", &[150], Some(-8889)),
];

const OWN_CASES: &[Case] = &[
    ("ownBits", &[2], Some(111_111_111)), ("ownBits", &[0], Some(1_001_001)),
    ("slotUse", &[1], Some(1100)), ("slotUse", &[2], Some(1101)), ("slotUse", &[0], Some(1000)),
    ("ownLeaks", &[2], Some(11_111_221_200)), ("ownLeaks", &[0], Some(100_200_100)),
];

const NARROW_TYPES_SAL: &str = "\
record Mixed\n  a: Int8\n  c: UInt8\n  b: Int16\n  d: Int32\n  e: Float32\n  f: UInt16\n  g: UInt32\n  h: Int\nend\n\
record Rights\n  builtin: UInt16\n  custom: UInt64\nend\n\
choice FieldPolicy\n  Open\n  Sensitive\n  Secret\n  Capability(slot: UInt32)\nend\n\
choice PolicyFold\n  NoFold\n  SomeFold(p: FieldPolicy)\nend\n\
function dec8(edit x: Int8)\n  x = x - (1 as Int8)\nend\nfunction decU8(edit x: UInt8)\n  x = x - (1 as UInt8)\nend\n\
function inc16(edit x: Int16)\n  x = x + (1 as Int16)\nend\nfunction decU16(edit x: UInt16)\n  x = x - (1 as UInt16)\nend\n\
function neg32(edit x: Int32)\n  x = (0 as Int32) - x\nend\nfunction decU32(edit x: UInt32)\n  x = x - (1 as UInt32)\nend\n\
function twiceF(edit x: Float32)\n  x = x * (2.0 as Float32)\nend\n\
function mkMixed(k: Int) returns Mixed\n  let a: Int8 = -1\n  let c: UInt8 = 255\n  let b: Int16 = -2\n  let d: Int32 = -3\n\
  let e: Float32 = 1.5\n  let f: UInt16 = 65535\n  let g: UInt32 = 4294967295\n  return Mixed(a: a, c: c, b: b, d: d, e: e, f: f, g: g, h: k)\nend\n\
function pick(m: Mixed, i: Int) returns Int\n  if i == 0\n    return m.a as Int\n  end\n  if i == 1\n    return m.c as Int\n  end\n\
  if i == 2\n    return m.b as Int\n  end\n  if i == 3\n    return m.d as Int\n  end\n  if i == 4\n    return (m.e * (4.0 as Float32)) as Int\n  end\n\
  if i == 5\n    return m.f as Int\n  end\n  if i == 6\n    return m.g as Int\n  end\n  return m.h\nend\n";

const NARROW_FNS_SAL: &str = "\
function mixedFields(i: Int) returns Int\n  return pick(mkMixed(7), i)\nend\n\
function mixedEdits(i: Int) returns Int\n  var m = mkMixed(7)\n  dec8(edit m.a)\n  decU8(edit m.c)\n  inc16(edit m.b)\n  neg32(edit m.d)\n\
  twiceF(edit m.e)\n  decU16(edit m.f)\n  decU32(edit m.g)\n  return pick(m, i)\nend\n\
function oneEdit(i: Int) returns Int\n  var m = mkMixed(7)\n  decU8(edit m.c)\n  return pick(m, i)\nend\n\
function localEdits(i: Int) returns Int\n  var a: Int8 = -127\n  var b: UInt16 = 65535\n  var c: Int16 = -32768\n  var d: Int32 = -2147483647\n\
  dec8(edit a)\n  decU16(edit b)\n  inc16(edit c)\n  neg32(edit d)\n\
  return (a as Int) * 1000000000000 + (b as Int) * 10000000 + (c as Int) * 100 + (d as Int) * i\nend\n\
function arr16(i: Int) returns Int\n  let top: UInt16 = 65535\n\
  var xs: Array<UInt16, 5> = [1 as UInt16, 2 as UInt16, 3 as UInt16, 4 as UInt16, 5 as UInt16]\n  arraySet(edit xs, i, top)\n\
  var acc = 0\n  for j in 0..5\n    acc = acc + (arrayGet(xs, j) as Int) * (j + 1)\n  end\n  return acc\nend\n\
function arr32(i: Int) returns Int\n  let n: Int32 = -7\n  let big: UInt32 = 4294967295\n  var xs: Array<Int32, 4> = [n, n, n, n]\n\
  var us: Array<UInt32, 4> = [big, big, big, big]\n  arraySet(edit xs, i, 5 as Int32)\n  arraySet(edit us, i, 1 as UInt32)\n\
  var acc = 0\n  for j in 0..4\n    acc = acc + (arrayGet(xs, j) as Int) + (arrayGet(us, j) as Int)\n  end\n  return acc\nend\n\
function slice16(a: Int, b: Int) returns Int\n  let m: Int16 = -300\n  let arr: Array<Int16, 6> = [m, 1 as Int16, m, 2 as Int16, m, 3 as Int16]\n\
  let t = subSlice(asSlice(arr), a, b)\n  var acc = sliceLength(t)\n  for i in 0..sliceLength(t)\n    acc = acc * 1000 + (sliceGet(t, i) as Int)\n  end\n  return acc\nend\n\
function floats(i: Int) returns Int\n  var fs: Array<Float32, 3> = [0.5 as Float32, 1.5 as Float32, 2.5 as Float32]\n  arraySet(edit fs, i, 10.25 as Float32)\n\
  var acc: Float32 = 0.0 as Float32\n  for j in 0..3\n    acc = acc + arrayGet(fs, j) * (4.0 as Float32)\n  end\n  return acc as Int\nend\n";

const POLICY_SAL: &str = "\
function policyFor(k: Int) returns FieldPolicy\n  if k == 0\n    return Open\n  end\n  if k == 1\n    return Sensitive\n  end\n\
  if k == 2\n    return Secret\n  end\n  return Capability(slot: k as UInt32)\nend\n\
function policyCode(p: FieldPolicy) returns Int\n  return match p\n    case Open\n      -1\n    case Sensitive\n      -2\n    case Secret\n      -3\n\
    case Capability(slot)\n      slot as Int\n  end\nend\n\
function foldFor(k: Int) returns PolicyFold\n  if k < 0\n    return NoFold\n  end\n  return SomeFold(p: policyFor(k))\nend\n\
function foldCode(k: Int) returns Int\n  return match foldFor(k)\n    case NoFold\n      -100\n    case SomeFold(p)\n      policyCode(p)\n  end\nend\n\
function policyArray(i: Int, k: Int) returns Int\n\
  var ps: Array<FieldPolicy, 8> = [Open, Sensitive, Secret, Capability(slot: 1 as UInt32), Open, Capability(slot: 2 as UInt32), Secret, Sensitive]\n\
  arraySet(edit ps, i, policyFor(k))\n  var acc = 0\n  for j in 0..8\n    acc = acc * 10 + policyCode(arrayGet(ps, j)) + 3\n  end\n  return acc\nend\n\
function samePolicy(a: Int, b: Int) returns Int\n  if policyFor(a) == policyFor(b)\n    return 1\n  end\n  return 0\nend\n\
function mkRights(k: Int) returns Rights\n  return Rights(builtin: k as UInt16, custom: (k * 1000) as UInt64)\nend\n\
function rightsSum(k: Int) returns Int\n  let r = mkRights(k)\n  return (r.builtin as Int) * 1000000000 + (r.custom as Int)\nend\n";

const NARROW_CASES: &[Case] = &[
    ("mixedFields", &[0], Some(-1)), ("mixedFields", &[1], Some(255)), ("mixedFields", &[2], Some(-2)), ("mixedFields", &[3], Some(-3)),
    ("mixedFields", &[4], Some(6)), ("mixedFields", &[5], Some(65535)), ("mixedFields", &[6], Some(4_294_967_295)), ("mixedFields", &[7], Some(7)),
    ("mixedEdits", &[0], Some(-2)), ("mixedEdits", &[1], Some(254)), ("mixedEdits", &[2], Some(-1)), ("mixedEdits", &[3], Some(3)),
    ("mixedEdits", &[4], Some(12)), ("mixedEdits", &[5], Some(65534)), ("mixedEdits", &[6], Some(4_294_967_294)), ("mixedEdits", &[7], Some(7)),
    ("oneEdit", &[0], Some(-1)), ("oneEdit", &[1], Some(254)), ("oneEdit", &[2], Some(-2)), ("oneEdit", &[6], Some(4_294_967_295)),
    ("localEdits", &[1], Some(-128_000_000_000_000 + 655_340_000_000 - 3_276_700 + 2_147_483_647)),
    ("arr16", &[2], Some(196_651)), ("arr16", &[0], Some(65_589)), ("arr16", &[4], Some(327_705)), ("arr16", &[5], None),
    ("arr32", &[1], Some(12_884_901_870)), ("arr32", &[4], None),
    ("slice16", &[1, 4], Some(3_000_700_002)), ("slice16", &[4, 6], Some(1_700_003)), ("slice16", &[0, 7], None),
    ("floats", &[1], Some(53)), ("floats", &[0], Some(57)), ("floats", &[3], None),
    ("foldCode", &[-1], Some(-100)), ("foldCode", &[0], Some(-1)), ("foldCode", &[2], Some(-3)), ("foldCode", &[77], Some(77)),
    ("foldCode", &[4_294_967_295], Some(4_294_967_295)), ("foldCode", &[4_294_967_296], None),
    ("policyArray", &[3, 0], Some(21_022_501)), ("policyArray", &[0, 9], Some(121_042_501)), ("policyArray", &[7, 4_294_967_295], Some(4_316_009_798)),
    ("policyArray", &[8, 0], None),
    ("samePolicy", &[0, 0], Some(1)), ("samePolicy", &[5, 5], Some(1)), ("samePolicy", &[5, 6], Some(0)), ("samePolicy", &[1, 2], Some(0)), ("samePolicy", &[0, 3], Some(0)),
    ("rightsSum", &[3], Some(3_000_003_000)), ("rightsSum", &[65535], Some(65_535_065_535_000)), ("rightsSum", &[65536], None),
];

fn run_jit(module: &Module, cases: &[Case]) {
    let jit = compile_module_native(module).expect("Cranelift JIT");
    for (name, args, exp) in cases {
        let _guard = lock_and_reset();
        let got = match jit.call_i64(name, args) {
            Ok(v) => Some(v),
            Err(JitError::RuntimeTrap { .. }) => None,
            Err(e) => panic!("JIT {name}{args:?}: {e}"),
        };
        assert_eq!(got, *exp, "JIT {name}{args:?}");
        assert_eq!(sal_rt_live_allocations(), 0, "JIT {name}{args:?} leaked runtime allocations");
    }
}

/// Every entry name of `cases` (the exported roots for `--entry`).
fn entries(cases: &[Case]) -> Vec<String> {
    let mut names: Vec<String> = cases.iter().map(|(n, _, _)| (*n).to_string()).collect();
    names.sort();
    names.dedup();
    names
}

/// LLVM `-O3` with `--entry` (internal helpers return small aggregates by SSA) and `-Oz`
/// without, plus Cranelift AOT, each linked against `libsal_rt.a`.
fn run_native(label: &str, module: &Module, cases: &[Case]) {
    if find_clang().is_none() {
        eprintln!("skipping `{label}` native execution: no clang found");
        return;
    }
    let dir = TempDir::new(label);
    let pairs: Vec<(&str, &[i64])> = cases.iter().map(|&(n, a, _)| (n, a)).collect();
    let c_main = c_harness(&pairs, false);
    for (opt, roots) in [(LlvmOptLevel::O3, Some(entries(cases))), (LlvmOptLevel::Oz, None)] {
        let options = LlvmBuildOptions { opt, entries: roots, ..LlvmBuildOptions::default() };
        let art = compile_module_llvm_object(module, &options).unwrap_or_else(|e| panic!("{label}: LLVM {opt:?}: {e}"));
        let exe = link_object(dir.path(), &format!("{opt:?}"), &art.object_bytes, &c_main, true);
        for (idx, (name, args, exp)) in cases.iter().enumerate() {
            let got = match run_native_case(&exe, idx) { NativeOutcome::Value(v) => Some(v), NativeOutcome::Trap => None };
            assert_eq!(got, *exp, "{label}: LLVM {opt:?} {name}{args:?}");
        }
    }
    let (archive, flags) = cached_runtime_staticlib();
    let (_aot_dir, exe) = compile_and_link_aot(module, &c_main, label, Some((archive, flags)));
    for (idx, (name, args, exp)) in cases.iter().enumerate() {
        let got = match parse_native_output(&run_aot_case(&exe, &idx.to_string()), label) {
            NativeOutcome::Value(v) => Some(v),
            NativeOutcome::Trap => None,
        };
        assert_eq!(got, *exp, "{label}: AOT {name}{args:?}");
    }
}

fn run_wasm(module: &Module, cases: &[Case]) {
    if !node_available() {
        eprintln!("skipping WebAssembly execution: no node found");
        return;
    }
    let artifact = compile_module_wasm(module).expect("compile WASM");
    for (name, args, exp) in cases {
        let _guard = lock_and_reset();
        let got = run_wasm_with_runtime(&artifact.bytes, name, args).ok();
        assert_eq!(got, *exp, "WASM {name}{args:?}");
    }
}

/// With `--entry`, every `internal` helper returning a plain (no `Decimal` / `Own` / view)
/// record or choice of 1..=16 bytes returns by SSA with no `sret`: `(name, size, LLVM type)`.
fn assert_small_returns_are_ssa(module: &Module, cases: &[Case]) -> Vec<(String, u32, String)> {
    let roots = entries(cases);
    let root_refs: Vec<&str> = roots.iter().map(String::as_str).collect();
    let mir = lower_module_to_mir(module, Some(&root_refs)).expect("lower with entries");
    let ir = emit_module_llvm_ir(module, Some(&root_refs)).expect("emit with --entry");
    let mut seen = Vec::new();
    for f in mir.functions.iter().filter(|f| !roots.contains(&f.name)) {
        let plain = matches!(f.ret, sal_mir::mir::MirType::Record(_) | sal_mir::mir::MirType::Choice(_))
            && !mir.contains_decimal(&f.ret)
            && !mir.needs_drop(&f.ret)
            && !mir.holds_view(&f.ret);
        let size = mir.size_of(&f.ret);
        if !plain || size > 16 {
            continue;
        }
        let head = format!("@\"{}\"(", f.name);
        let line = ir.lines().find(|l| l.starts_with("define ") && l.contains(&head)).unwrap_or_else(|| panic!("no define of `{}`", f.name));
        let ty = line.strip_prefix("define internal ").and_then(|rest| rest.split_once(" @\"")).map(|(ty, _)| ty.to_string());
        let ty = ty.unwrap_or_else(|| panic!("{} must be internal: {line}", f.name));
        assert!(!line.contains("%sret") && !ty.starts_with("ptr"), "{} ({size} B) must return by SSA: {line}", f.name);
        seen.push((f.name.clone(), size, ty));
    }
    seen
}

#[test]
fn compact_fields_arrays_choices_and_slices_agree_on_every_backend() {
    let module = check_sal(&common_src());
    let seen = assert_small_returns_are_ssa(&module, COMMON_CASES);
    eprintln!("SSA small returns: {seen:?}");
    let typed = [("pickFlag", 2, "{ i8, i8 }"), ("mkBits", 3, "{ i8, i8, i8 }"), ("policyFor", 4, "{ i8, i8, i8, i8 }")];
    // Five lanes (`foldFor`) or an `i64` and an `i8` payload at one offset keep opaque words.
    let opaque = [("foldFor", 5, "i64"), ("pickBig", 16, "{ i64, i64 }"), ("check", 16, "{ i64, i64 }")];
    for (helper, size, ty) in typed.into_iter().chain(opaque) {
        assert!(seen.contains(&(helper.to_string(), size, ty.to_string())), "`{helper}` ({size} B) must return `{ty}` by SSA: {seen:?}");
    }
    run_jit(&module, COMMON_CASES);
    run_wasm(&module, COMMON_CASES);
    run_native("compact_common", &module, COMMON_CASES);
}

#[test]
fn compact_own_boxes_and_owning_choices_agree_and_release_everything() {
    let module = check_sal(&format!("{TYPES_SAL}{OWN_SAL}"));
    run_jit(&module, OWN_CASES);
    run_native("compact_own", &module, OWN_CASES);
}

#[test]
fn narrow_ints_and_float32_pack_to_natural_widths_on_every_backend() {
    let module = check_sal(&format!("{NARROW_TYPES_SAL}{NARROW_FNS_SAL}{POLICY_SAL}"));
    let mir = lower_module_to_mir(&module, None).expect("lower narrow module");
    let rec = |n: &str| mir.records.get(n).map(|r| (r.size, r.align, r.fields.iter().map(|f| f.offset).collect::<Vec<_>>()));
    assert_eq!(rec("Mixed"), Some((32, 8, vec![0, 1, 2, 4, 8, 12, 16, 24])));
    assert_eq!(rec("Rights"), Some((16, 8, vec![0, 8])));
    let ch = |n: &str| mir.choices.get(n).map(|c| (c.size, c.align));
    assert_eq!((ch("FieldPolicy"), ch("PolicyFold")), (Some((8, 4)), Some((12, 4))));
    let policy = MirType::Choice("FieldPolicy".to_string());
    assert_eq!(mir.size_of(&MirType::Array(Box::new(policy), 8)), 64, "Array<FieldPolicy, 8> is one cache line");
    let packed = |w: IntWidth, n: usize| mir.size_of(&MirType::Array(Box::new(MirType::Int(w)), n));
    assert_eq!((packed(IntWidth::UInt16, 5), packed(IntWidth::UInt32, 4), packed(IntWidth::Int8, 3)), (10, 16, 3));
    assert_eq!(mir.size_of(&MirType::Array(Box::new(MirType::Float32), 3)), 12);
    let seen = assert_small_returns_are_ssa(&module, NARROW_CASES);
    eprintln!("SSA small returns: {seen:?}");
    for (helper, size, ty) in [("policyFor", 8, "{ i8, i32 }"), ("foldFor", 12, "{ i8, i8, i32 }"), ("mkRights", 16, "{ i16, i64 }")] {
        assert!(seen.contains(&(helper.to_string(), size, ty.to_string())), "`{helper}` ({size} B) must return `{ty}` by SSA: {seen:?}");
    }
    let roots = entries(NARROW_CASES);
    let ir = emit_module_llvm_ir(&module, Some(&roots.iter().map(String::as_str).collect::<Vec<_>>())).expect("emit --entry");
    assert!(ir.contains("extractvalue { i8, i8, i32 } ") && ir.contains("insertvalue { i8, i32 } "), "lanes are typed:\n{ir}");
    assert!(ir.lines().any(|l| l.starts_with("define internal i64 @\"mkMixed\"(") && l.contains("dereferenceable(32) %sret")), "32-byte Mixed keeps sret");
    run_jit(&module, NARROW_CASES);
    run_wasm(&module, NARROW_CASES);
    run_native("compact_narrow", &module, NARROW_CASES);
}

//! `sal emit js --proofs` (Wave 1E-JS): certified sites print as exact `BigInt` operators and
//! guard-free element access, while unproved sibling sites, stale `FIR` hashes, forged hashes,
//! unknown site ids and SMT-only facts keep every check (fail-closed). When `node` is present the
//! proved and plain modules are run side by side for exact parity and unproved-site traps.

use sal_core::ast::Module;
use sal_emit::{EmitTarget, JsProvedEmit, emit_js_with_proofs, emit_module};
use sal_mir::facts::{FactTrust, FnFacts, ProvedFacts, fir_fn_hash};
use sal_mir::fir::{ObligationSite, SiteKind, SitePart, lower_spec_to_fir_partial};
use sal_mir::mir::SiteId;
use sal_mir::spec::lower_module_to_spec_mir;
use std::fs;
use std::process::Command;

mod common;

use common::{TempDir, check_sal, node_available, output_text};

const SRC: &str = "function mix(a: Int32, b: Int32) returns Int32
  effects none
  requires a >= -1000 and a <= 1000
  requires b >= 1 and b <= 1000
do
  let p = a * b
  let q = p / b
  let r = p % b
  return -(q + r - a)
end

function bits(x: UInt32, s: UInt32) returns UInt32
  effects none
  requires s < 32
do
  let l = x << s
  let r = x >> s
  return rotateLeft(l ^ r, s)
end

function narrow(v: Int64, w: Int) returns Int32
  effects none
  requires v >= -100000 and v <= 100000
  requires w >= 0 and w <= 255
do
  let a = v as Int32
  let b = w as UInt8
  return a + (b as Int32)
end

function table(i: Int, v: Int) returns Int
  effects none
  requires i >= 0 and i < 4
  requires v >= 0 and v <= 1000
do
  var xs = [10, 20, 30, 40]
  arraySet(edit xs, i, v)
  let s = subSlice(asSlice(xs), 1, 4)
  return arrayGet(xs, i) + sliceGet(s, 0)
end

function clamp(x: Int) returns Int
  effects none
  ensures result >= 0
do
  if x < 0
    return 0
  end
  return x
end

function addSib(a: Int32, b: Int32) returns Int32
  effects none
  requires a >= 0 and a <= 1000
do
  let s = a + a
  return s + b
end
";

/// Every runtime guard a certified site may drop.
const GUARDS: [&str; 15] = [
    "salAdd(", "salSub(", "salMul(", "salDiv(", "salRem(", "salNeg(", "salShl(", "salShr(", "salRot(",
    "salCastInt(", "salFloatToInt(", "salIndex(", "salSet(", "salSliceGet(", "salSubSlice(",
];

/// Facts for every function of `module` (JS-resolved `FIR`), with `trust(fn, site, nth)` deciding
/// each site (`nth`: index among the function's body sites of the same kind).
fn facts_for(module: &Module, trust: &dyn Fn(&str, &ObligationSite, usize) -> Option<FactTrust>) -> ProvedFacts {
    let resolved = sal_core::resolve_module_for_target_cow(module, sal_core::TargetId::Js);
    let spec = lower_module_to_spec_mir(&resolved, None).unwrap_or_else(|e| panic!("spec: {e}"));
    let (fir, skipped) = lower_spec_to_fir_partial(&spec);
    assert!(skipped.is_empty(), "FIR skipped {skipped:?}");
    let mut facts = ProvedFacts::default();
    for f in &fir.functions {
        let nth = |s: &ObligationSite| f.sites.iter().take_while(|t| t.id != s.id).filter(|t| t.kind == s.kind && t.part == SitePart::Body).count();
        let elide_sites = f.sites.iter().filter_map(|s| trust(&f.name, s, nth(s)).map(|t| (s.id, t))).collect();
        facts.functions.insert(f.name.clone(), FnFacts { fir_hash: fir_fn_hash(&fir, f), elide_sites });
    }
    facts
}

/// Certifies every site except the second body `+` of `addSib` (unbounded `b`: it must trap).
fn sound(f: &str, s: &ObligationSite, nth: usize) -> Option<FactTrust> {
    (!(f == "addSib" && s.kind == SiteKind::AddOverflow && nth == 1)).then_some(FactTrust::Certified)
}

fn proved(module: &Module, facts: &ProvedFacts, allow_smt: bool) -> JsProvedEmit {
    emit_js_with_proofs(module, facts, allow_smt).unwrap_or_else(|e| panic!("emit js --proofs: {e}"))
}

/// The text of `export function name(..) { .. }` in `js`.
fn body<'a>(js: &'a str, name: &str) -> &'a str {
    let head = format!("export function {name}(");
    let start = js.find(&head).unwrap_or_else(|| panic!("no `{name}` in:\n{js}"));
    let len = js[start..].find("\n}\n").unwrap_or_else(|| panic!("unterminated `{name}`"));
    &js[start..start + len]
}

fn guards_in(text: &str) -> Vec<&'static str> {
    GUARDS.iter().copied().filter(|g| text.contains(g)).collect()
}

#[test]
fn certified_sites_drop_checked_wrappers_and_contracts() {
    let module = check_sal(SRC);
    let out = proved(&module, &facts_for(&module, &sound), false);
    for f in ["mix", "bits", "narrow", "table", "clamp"] {
        assert_eq!(guards_in(body(&out.code, f)), Vec::<&str>::new(), "`{f}` kept a guard:\n{}", body(&out.code, f));
    }
    assert!(out.elided.contains(&"clamp ensures 0".to_string()), "{:?}", out.notes);
    assert!(!body(&out.code, "clamp").contains("salTrap(4)"), "{}", body(&out.code, "clamp"));
    // Exported `requires` stay: the host may call any function with any argument.
    for f in ["mix", "bits", "narrow", "table", "addSib"] {
        assert!(body(&out.code, f).contains("salTrap(4)"), "`{f}` lost its `requires`:\n{}", body(&out.code, f));
    }
    assert!(out.body.iter().any(|l| l.starts_with("mix: ")), "{:?}", out.body);
    // Exact BigInt / guard-free spellings.
    let mix = body(&out.code, "mix");
    assert!(mix.contains(" * (") && mix.contains(" / (") && mix.contains(" % (") && mix.contains("(-("), "{mix}");
    assert!(body(&out.code, "bits").contains("salRotRaw(") && body(&out.code, "bits").contains("salWrap("), "{}", body(&out.code, "bits"));
    let table = body(&out.code, "table");
    assert!(table.contains("[Number(") && table.contains("salSliceAt(") && table.contains("salSubSliceAt("), "{table}");
    assert!(!out.code.contains("export function mix$proved"), "no clone may be exported");
    // `clamp` is pure, `requires`-free and fully certified; functions with `requires` never are.
    assert!(out.total.contains("clamp") && !out.total.contains("mix") && !out.all_total, "{:?}", out.total);
}

#[test]
fn unproved_sibling_site_keeps_its_guard() {
    let module = check_sal(SRC);
    let out = proved(&module, &facts_for(&module, &sound), false);
    let sib = body(&out.code, "addSib");
    assert_eq!(sib.matches("salAdd(").count(), 1, "exactly the unproved `+` stays checked:\n{sib}");
    // Leaving one `mix` site unproved keeps only that guard.
    let one = |f: &str, s: &ObligationSite, n: usize| (!(f == "mix" && s.kind == SiteKind::MulOverflow)).then_some(()).and(sound(f, s, n));
    let out = proved(&module, &facts_for(&module, &one), false);
    assert_eq!(guards_in(body(&out.code, "mix")), ["salMul("], "{}", body(&out.code, "mix"));
}

#[test]
fn stale_forged_and_untrusted_facts_fail_closed() {
    let module = check_sal(SRC);
    let plain = emit_module(&module, EmitTarget::Js).unwrap_or_else(|e| panic!("emit js: {e}"));
    let good = facts_for(&module, &sound);
    // A one-token edit of `mix` makes its facts stale; the other functions keep theirs.
    let edited = check_sal(&SRC.replacen("let p = a * b", "let p = b * a", 1));
    let out = proved(&edited, &good, false);
    assert!(body(&out.code, "mix").contains("salMul("), "{}", body(&out.code, "mix"));
    assert!(guards_in(body(&out.code, "bits")).is_empty(), "{}", body(&out.code, "bits"));
    assert!(out.notes.iter().any(|n| n.contains("`mix`") && n.contains("FIR hash mismatch")), "{:?}", out.notes);
    // Forged hashes, unknown site ids, and SMT-only facts without `--elide=smt` elide nothing.
    let mut forged = good.clone();
    for ff in forged.functions.values_mut() {
        ff.fir_hash[0] ^= 1;
    }
    let mut bogus = good.clone();
    for ff in bogus.functions.values_mut() {
        ff.elide_sites = (900..930).map(|i| (SiteId(i), FactTrust::Certified)).collect();
    }
    let smt = facts_for(&module, &|_, _, _| Some(FactTrust::SmtChecked));
    for (label, facts) in [("forged", &forged), ("bogus", &bogus), ("smt", &smt), ("empty", &ProvedFacts::default())] {
        let out = proved(&module, facts, false);
        assert_eq!(out.code, plain, "{label}: output must equal the unproved emit");
        assert!(out.elided.is_empty() && out.body.is_empty(), "{label}: {:?} {:?}", out.elided, out.body);
    }
    // `--elide=smt` admits SMT facts for contracts only; body checks need certified facts.
    let out = proved(&module, &smt, true);
    assert!(out.elided.contains(&"clamp ensures 0".to_string()), "{:?}", out.notes);
    assert!(body(&out.code, "mix").contains("salMul("), "{}", body(&out.code, "mix"));
}

#[test]
fn plain_emit_is_unchanged_and_keeps_every_guard() {
    let module = check_sal(SRC);
    let plain = emit_module(&module, EmitTarget::Js).unwrap_or_else(|e| panic!("emit js: {e}"));
    assert!(!plain.contains("salRotRaw") && !plain.contains("salSliceAt"), "proved runtime leaked into a plain emit");
    for f in ["mix", "bits", "narrow", "table"] {
        assert!(!guards_in(body(&plain, f)).is_empty(), "`{f}` lost its guards:\n{}", body(&plain, f));
    }
    assert!(body(&plain, "clamp").contains("salTrap(4)"), "{}", body(&plain, "clamp"));
}

const HARNESS: &str = r#"import * as P from './plain.mjs';
import * as Q from './proved.mjs';
let n = 0;
function same(name, ...args) {
  const a = P[name](...args), b = Q[name](...args);
  if (a !== b) throw new Error(`${name}(${args}) proved ${b} !== plain ${a}`);
  n++;
}
function traps(name, re, ...args) {
  for (const M of [P, Q]) {
    let msg = null;
    try { M[name](...args); } catch (e) { msg = String(e.message); }
    if (msg === null || !re.test(msg)) throw new Error(`${name}(${args}): expected ${re}, got ${msg}`);
  }
}
for (const a of [-1000n, -7n, 0n, 1n, 999n, 1000n]) for (const b of [1n, 2n, 7n, 1000n]) same("mix", a, b);
for (const x of [0n, 1n, 0xdeadbeefn, 4294967295n]) for (const s of [0n, 1n, 13n, 31n]) same("bits", x, s);
for (const v of [-100000n, 0n, 99999n]) for (const w of [0n, 7n, 255n]) same("narrow", v, w);
for (const i of [0n, 1n, 2n, 3n]) for (const v of [0n, 7n, 1000n]) same("table", i, v);
for (const x of [-5n, 0n, 9n]) same("clamp", x);
for (const a of [0n, 1000n]) for (const b of [-5n, 2147481647n]) same("addSib", a, b);
traps("addSib", /SAL integer overflow/, 1000n, 2147483647n);
traps("mix", /SAL contract violation/, 1001n, 1n);
traps("table", /SAL contract violation/, 4n, 0n);
traps("narrow", /SAL contract violation/, 0n, 256n);
traps("bits", /SAL contract violation/, 1n, 32n);
if (Object.keys(Q).some((k) => k.includes("$"))) throw new Error("a proved clone is exported");
console.log(`parity ok: ${n}`);
"#;

#[test]
fn node_runs_proved_and_plain_with_exact_parity() {
    if !node_available() {
        eprintln!("node not found: skipping proved/plain JS parity run");
        return;
    }
    let module = check_sal(SRC);
    let plain = emit_module(&module, EmitTarget::Js).unwrap_or_else(|e| panic!("emit js: {e}"));
    let out = proved(&module, &facts_for(&module, &sound), false);
    assert!(out.code.len() < plain.len() + 600, "proved module should not grow much");
    let dir = TempDir::new("js_proofs");
    for (file, text) in [("plain.mjs", plain.as_str()), ("proved.mjs", out.code.as_str()), ("run.mjs", HARNESS)] {
        fs::write(dir.path().join(file), text).unwrap_or_else(|e| panic!("write {file}: {e}"));
    }
    let run = Command::new("node").arg(dir.path().join("run.mjs")).output().unwrap_or_else(|e| panic!("spawn node: {e}"));
    let text = output_text(&run);
    assert!(run.status.success(), "node failed:\n{text}\n--- proved ---\n{}", out.code);
    assert!(text.contains("parity ok: 68"), "{text}");
}

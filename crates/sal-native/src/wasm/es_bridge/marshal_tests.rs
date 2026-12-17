//! Unit tests for lazy `String` / `Bytes` loader marshaling: signature refinement, `Secret`
//! withholding, laziness, and a Node.js round trip of the rendered loader against a mock
//! `__sal_js_*` heap (the real heap exports arrive with `wasm/heap_str.rs`).

use super::marshal::{HeapNeeds, refine_heap_sigs};
use super::{ExportParam, ExportRet, ExportSig, render_es_bridge};
use sal_mir::mir::{MirFunction, MirModule};
use std::fmt::Write as _;
use std::process::Command;

const HEAP_SAL: &str = "\
function greet(name: String) returns String\n  effects none\ndo\n  return name\nend\n\
function blobLen(b: Bytes) returns Int\n  effects none\ndo\n  return 0\nend\n\
function bad() returns String\n  effects none\ndo\n  return \"x\"\nend\n\
function keyLen(k: Secret<String>) returns Int\n  effects none\ndo\n  return 0\nend\n\
function macLen(k: Secret<Bytes>) returns Int\n  effects none\ndo\n  return 0\nend\n\
function marshal(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n";

const HEAP_JS_MARKERS: &[&str] = &["TextDecoder", "TextEncoder", "readString", "readBytes", "__sal_js_", "marshal:"];

fn lower(src: &str) -> Result<MirModule, String> {
    let module = sal_core::parse_module(src).map_err(|e| format!("parse: {e}"))?;
    sal_core::check_module(&module).map_err(|e| format!("check: {e}"))?;
    sal_mir::mir::lower_module_to_mir(&module, None).map_err(|e| format!("lower: {e:?}"))
}

/// Signatures as `export_sigs` builds them before heap refinement: every parameter an `i64`.
fn base_sigs<'m>(fns: &[&'m MirFunction]) -> Vec<ExportSig<'m>> {
    fns.iter()
        .map(|f| ExportSig {
            name: f.name.as_str(),
            params: f.params.iter().map(|p| (p.name.as_str(), ExportParam::I64)).collect(),
            ret: ExportRet::Plain,
        })
        .collect()
}

#[test]
fn refine_marks_plain_heap_values_and_withholds_secrets() {
    let mir = lower(HEAP_SAL);
    assert!(mir.is_ok(), "{:?}", mir.as_ref().err());
    let Ok(mir) = mir else { return };
    let fns: Vec<&MirFunction> = mir.functions.iter().collect();
    let refined = refine_heap_sigs(&base_sigs(&fns), &mir, &fns);
    let shape = |name: &str| refined.iter().find(|s| s.name == name).map(|s| (s.params.iter().map(|p| p.1).collect::<Vec<_>>(), s.ret));
    assert_eq!(shape("greet"), Some((vec![ExportParam::Str], ExportRet::Str)));
    assert_eq!(shape("blobLen"), Some((vec![ExportParam::Bytes], ExportRet::Plain)));
    assert_eq!(shape("bad"), Some((vec![], ExportRet::Str)));
    assert_eq!(shape("keyLen").map(|s| s.1), Some(ExportRet::Withheld));
    assert_eq!(shape("macLen").map(|s| s.1), Some(ExportRet::Withheld));
    assert_eq!(shape("marshal"), Some((vec![ExportParam::I64], ExportRet::Plain)));
    let again = refine_heap_sigs(&refined, &mir, &fns);
    let rets = |v: &[ExportSig<'_>]| v.iter().map(|s| s.ret).collect::<Vec<_>>();
    assert_eq!(rets(&again), rets(&refined), "refinement is idempotent");
    assert_eq!(HeapNeeds::of(&refined), HeapNeeds { strings: true, bytes: true });
    let secrets_only: Vec<ExportSig<'_>> = refined.into_iter().filter(|s| s.ret == ExportRet::Withheld).collect();
    assert!(!HeapNeeds::of(&secrets_only).any(), "withheld exports need no marshaling helpers");
}

#[test]
fn zero_heap_loaders_emit_no_marshaling() {
    let mir = lower("function inc(x: Int) returns Int\n  effects none\ndo\n  return x + 1\nend\n");
    assert!(mir.is_ok(), "{:?}", mir.as_ref().err());
    let Ok(mir) = mir else { return };
    let fns: Vec<&MirFunction> = mir.functions.iter().collect();
    let js = render_es_bridge(&base_sigs(&fns), &mir, &fns, false, None);
    for marker in HEAP_JS_MARKERS {
        assert!(!js.contains(marker), "zero-heap loader carries `{marker}`");
    }
}

/// The mock heap, the checks, and the `globalThis` shadowing run against the rendered loader.
const NODE_HARNESS: &str = r"
const loaderSrc = Buffer.from(LOADER_HEX, 'hex').toString('utf8');
const realWA = globalThis.WebAssembly, U8 = Uint8Array;
const mem = new realWA.Memory({ initial: 1 });
const heap = new Map(); let next = 1024, nextH = 1n, sp = 60000, secretCalls = 0;
const alloc = (len) => { const h = nextH++; heap.set(h, [next, len]); next += len + 1; return h; };
const loc = (h) => { const e = heap.get(h); if (!e) throw new Error('dangling handle ' + h); return e; };
const view = (h) => { const [at, len] = loc(h); return new U8(mem.buffer, at, len); };
const drop = (h) => { if (!heap.delete(h)) throw new Error('double drop ' + h); };
const mock = {
  memory: mem, __sal_sp_get: () => sp, __sal_sp_set: (v) => { sp = v; },
  __sal_js_str_new: alloc, __sal_js_str_ptr: (h) => loc(h)[0], __sal_js_str_len: (h) => loc(h)[1], __sal_js_str_drop: drop,
  __sal_js_bytes_new: alloc, __sal_js_bytes_ptr: (h) => loc(h)[0], __sal_js_bytes_len: (h) => loc(h)[1], __sal_js_bytes_drop: drop,
  greet: (h) => { const src = view(h), out = alloc(src.length + 3), d = view(out); d.set([104, 105, 32]); d.set(src, 3); return out; },
  blobLen: (h) => { const v = view(h); return BigInt(v.length * 1000 + v[v.length - 1]); },
  bad: () => { const h = alloc(2); view(h).set([0xc3, 0x28]); return h; },
  keyLen: () => { secretCalls++; return 0n; }, macLen: () => { secretCalls++; return 0n; },
  marshal: (x) => x + 1n,
};
globalThis.WebAssembly = { instantiate: async () => ({ instance: { exports: mock } }), RuntimeError: realWA.RuntimeError };
const check = (c, label) => { if (!c) throw new Error(label); };
const mustThrow = (label, Ctor, fn) => {
  try { fn(); } catch (e) { if (e instanceof Ctor) return e; throw new Error(label + ': wrong error ' + e); }
  throw new Error(label + ': did not throw');
};
(async () => {
  const mod = await import('data:text/javascript;base64,' + Buffer.from(loaderSrc).toString('base64'));
  const loaded = await mod.instantiateSal(new U8(0));
  check(loaded.greet('wörld 🦀 \u{FEFF}') === 'hi wörld 🦀 \u{FEFF}', 'UTF-8 round trip');
  check(loaded.greet('') === 'hi ', 'empty string');
  check(loaded.blobLen(new U8([1, 2, 250])) === 3250n, 'bytes argument');
  check(heap.size === 0, 'handles leaked after calls: ' + heap.size);
  mustThrow('lone surrogate', TypeError, () => loaded.greet('\uD800'));
  mustThrow('non-string', TypeError, () => loaded.greet(42));
  mustThrow('non-bytes', TypeError, () => loaded.blobLen([1, 2]));
  mustThrow('malformed UTF-8 result', TypeError, () => loaded.bad());
  check(heap.size === 0, 'handles leaked after failures: ' + heap.size);
  check(/Secret/.test(mustThrow('Secret<String>', TypeError, () => loaded.keyLen('k')).message), 'secret message');
  mustThrow('Secret<Bytes>', TypeError, () => loaded.macLen(new U8(1)));
  check(secretCalls === 0, 'a Secret export reached WebAssembly');
  check(loaded.exports.marshal(41n) === 42n, 'export named marshal stays on loaded.exports');
  const m = loaded.marshal;
  check(Object.isFrozen(m) && Object.getPrototypeOf(m) === null, 'marshal helpers frozen, null prototype');
  const hs = m.writeString('\u{FEFF}ß'); check(m.readString(hs) === '\u{FEFF}ß', 'leading BOM survives'); drop(hs);
  const hb = m.writeBytes(new U8([9, 8])), copy = m.readBytes(hb); view(hb)[0] = 0;
  check(copy[0] === 9 && copy.length === 2, 'readBytes returns a copy'); drop(hb);
  globalThis.TextDecoder = class { decode() { return 'pwned'; } };
  globalThis.TextEncoder = class { encode() { return new U8(0); } };
  globalThis.Uint8Array = Array; Reflect.apply = () => 'pwned';
  check(loaded.greet('x') === 'hi x', 'shadowed intrinsics intercepted marshaling');
  mock.greet = () => { sp = 4; throw new realWA.RuntimeError('unreachable'); };
  mustThrow('trap', realWA.RuntimeError, () => loaded.greet('x'));
  check(sp === 60000 && heap.size === 0, 'trap must rewind $sp and drop temporaries');
  console.log('MARSHAL_OK');
})().catch((e) => { console.error(e); process.exit(1); });
";

#[test]
fn rendered_loader_marshals_utf8_and_bytes_through_a_mock_heap() {
    let mir = lower(HEAP_SAL);
    assert!(mir.is_ok(), "{:?}", mir.as_ref().err());
    let Ok(mir) = mir else { return };
    let fns: Vec<&MirFunction> = mir.functions.iter().collect();
    let js = render_es_bridge(&base_sigs(&fns), &mir, &fns, false, None);
    for marker in HEAP_JS_MARKERS {
        assert!(js.contains(marker), "heap loader lacks `{marker}`");
    }
    let mut hex = String::with_capacity(js.len() * 2);
    for b in js.as_bytes() {
        let _ = write!(hex, "{b:02x}");
    }
    let script = NODE_HARNESS.replace("LOADER_HEX", &format!("'{hex}'"));
    let Ok(out) = Command::new("node").arg("-e").arg(&script).output() else {
        eprintln!("skipping loader marshaling run: node not found");
        return;
    };
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        out.status.success() && stdout.contains("MARSHAL_OK"),
        "node marshaling run failed:\nstdout: {stdout}\nstderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );
}

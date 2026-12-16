mod common;

use common::{check_sal, node_available, run_node_wasm_with_loader};
use sal_native::compile_module_wasm;

const RECORD_VIEWS_SAL: &str = r#"
unit PinCode: Int32

record Inner
  x: Int16
  y: UInt16
  ratio: Float32
  hiddenPin: Secret<PinCode>
end

record FrameState
  flag: Bool
  tiny: Int8
  byte: UInt8
  counter: Int32
  mask: UInt32
  ts: Int64
  seq: UInt64
  gain: Float64
  samples: Array<Int32, 4>
  bytes: Array<UInt8, 4>
  floats: Array<Float32, 2>
  doubles: Array<Float64, 2>
  inner: Inner
  secretToken: Secret<Int32>
  secretKey: Secret<Array<UInt8, 4>>
  secretArr: Array<Secret<Int32>, 2>
  secretInner: Secret<Inner>
end

record InternalOnly
  v: Int32
end

record SecretOnly
  k: Secret<Int64>
end

function mutateFrame(edit f: FrameState, delta: Int32) returns Int64
  effects none
do
  let loc = InternalOnly(v: delta)
  f.flag = not f.flag
  f.tiny = (f.tiny as Int32 + 2) as Int8
  f.byte = (f.byte as Int32 + 3) as UInt8
  f.counter = f.counter + loc.v
  f.mask = f.mask ^ (0x00FF00FF as UInt32)
  f.ts = f.ts + 1000
  f.seq = f.seq + (5 as UInt64)
  f.gain = f.gain * 2.0
  let s0 = arrayGet(f.samples, 0)
  let s3 = arrayGet(f.samples, 3)
  arraySet(edit f.samples, 1, s0 + s3 + delta)
  let b2 = arrayGet(f.bytes, 2)
  arraySet(edit f.bytes, 3, (b2 as Int32 + 1) as UInt8)
  arraySet(edit f.floats, 0, arrayGet(f.floats, 0) + (0.5 as Float32))
  arraySet(edit f.doubles, 1, arrayGet(f.doubles, 1) - 1.25)
  f.inner.x = (f.inner.x as Int32 - 5) as Int16
  f.inner.y = (f.inner.y as Int32 + 10) as UInt16
  f.inner.ratio = f.inner.ratio * (2.0 as Float32)
  return (f.counter as Int64) + f.ts + (arrayGet(f.samples, 1) as Int64)
end

function makeFrame(seed: Int32) returns FrameState
  effects none
do
  let innerVal = Inner(
    x: -12 as Int16,
    y: 40000 as UInt16,
    ratio: 1.25 as Float32,
    hiddenPin: secret<PinCode>(9999 PinCode)
  )
  let secretInnerVal = Inner(
    x: 1 as Int16,
    y: 2 as UInt16,
    ratio: 0.5 as Float32,
    hiddenPin: secret<PinCode>(7777 PinCode)
  )
  return FrameState(
    flag: true,
    tiny: -42 as Int8,
    byte: 200 as UInt8,
    counter: seed * 10,
    mask: 0xDEADBEEF as UInt32,
    ts: -9000000000000,
    seq: (9000000000000000000 as UInt64) + (9000000000000000000 as UInt64),
    gain: 3.5,
    samples: [seed, seed + 1, seed + 2, seed + 3],
    bytes: [10 as UInt8, 20 as UInt8, 30 as UInt8, 40 as UInt8],
    floats: [1.5 as Float32, -2.5 as Float32],
    doubles: [10.25, -20.75],
    inner: innerVal,
    secretToken: secret<Int32>(12345),
    secretKey: secret<Array<UInt8, 4>>([1 as UInt8, 2 as UInt8, 3 as UInt8, 4 as UInt8]),
    secretArr: [secret<Int32>(11), secret<Int32>(22)],
    secretInner: secret<Inner>(secretInnerVal)
  )
end

function consumeSecret(s: Secret<SecretOnly>) returns Int
  effects none
do
  return 1
end
"#;

#[test]
fn record_view_classes_roundtrip_all_fields_and_omit_secrets() {
    let artifact = compile_module_wasm(&check_sal(RECORD_VIEWS_SAL))
        .expect("compile record views SAL to wasm");
    let js = &artifact.js_loader;

    assert!(js.contains("export class FrameStateView"), "missing FrameStateView:\n{js}");
    assert!(js.contains("export class InnerView"), "missing InnerView:\n{js}");
    assert!(!js.contains("InternalOnlyView"), "local-only record leaked into views:\n{js}");
    assert!(!js.contains("SecretOnlyView"), "secret-only record leaked into views:\n{js}");
    for secret_field in ["secretToken", "secretKey", "secretArr", "secretInner", "hiddenPin"] {
        assert!(!js.contains(secret_field), "secret field `{secret_field}` must never appear in JS:\n{js}");
    }

    if !node_available() {
        return;
    }

    run_node_wasm_with_loader(
        &artifact.bytes,
        js,
        false,
        r#"
const { FrameStateView, InnerView } = mod;
if (typeof FrameStateView !== 'function' || typeof InnerView !== 'function') {
  throw new Error('missing named View class exports');
}
if (loaded.views.FrameState !== FrameStateView || loaded.views.Inner !== InnerView) {
  throw new Error('loaded.views must expose exported View classes');
}
if (Object.getPrototypeOf(loaded.views) !== null || !Object.isFrozen(loaded.views)) {
  throw new Error('loaded.views must be frozen null-prototype');
}
if (FrameStateView.BYTES <= 0 || InnerView.BYTES <= 0) {
  throw new Error('BYTES static property must be positive');
}

const expectRangeErr = (label, fn) => {
  let ok = false;
  try { fn(); } catch (err) { ok = err instanceof RangeError; }
  if (!ok) throw new Error('expected RangeError for ' + label);
};
const memLen = loaded.memory.buffer.byteLength;
expectRangeErr('ptr=0', () => new FrameStateView(loaded.memory, 0));
expectRangeErr('ptr=-8', () => new FrameStateView(loaded.memory, -8));
expectRangeErr('ptr=1.5', () => new FrameStateView(loaded.memory, 1.5));
expectRangeErr('ptr=NaN', () => new FrameStateView(loaded.memory, NaN));
expectRangeErr('ptr OOB partial', () => new FrameStateView(loaded.memory, memLen - FrameStateView.BYTES + 1));
expectRangeErr('ptr OOB end', () => new FrameStateView(loaded.memory, memLen));

const ptr = 1024;
const v = new FrameStateView(loaded.memory, ptr);
for (const secretProp of ['secretToken', 'secretKey', 'secretArr', 'secretInner']) {
  if (secretProp in v) throw new Error('secret prop exposed on FrameStateView: ' + secretProp);
}
if ('hiddenPin' in v.inner) throw new Error('secret prop exposed on InnerView: hiddenPin');

v.flag = true;
v.tiny = -10;
v.byte = 250;
v.counter = 100;
v.mask = 0x12345678;
v.ts = 5000n;
v.seq = 9007199254740995n;
v.gain = 2.25;
v.samples.set([10, 0, 30, 40]);
v.bytes.set([1, 2, 99, 0]);
v.floats.set([1.25, -3.5]);
v.doubles.set([4.5, 6.75]);
v.inner.x = -20;
v.inner.y = 50000;
v.inner.ratio = 1.5;

const checksum = loaded.mutateFrame(ptr, 7);
const expectedS1 = 10 + 40 + 7;
if (checksum !== BigInt(107) + 6000n + BigInt(expectedS1)) {
  throw new Error('unexpected checksum: ' + checksum);
}
if (v.flag !== false) throw new Error('flag=' + v.flag);
if (v.tiny !== -8) throw new Error('tiny=' + v.tiny);
if (v.byte !== 253) throw new Error('byte=' + v.byte);
if (v.counter !== 107) throw new Error('counter=' + v.counter);
if (v.mask !== ((0x12345678 ^ 0x00FF00FF) >>> 0)) throw new Error('mask=' + v.mask);
if (v.ts !== 6000n) throw new Error('ts=' + v.ts);
if (v.seq !== 9007199254741000n) throw new Error('seq=' + v.seq);
if (v.gain !== 4.5) throw new Error('gain=' + v.gain);
if (!(v.samples instanceof Int32Array) || v.samples[1] !== expectedS1) throw new Error('samples=' + v.samples);
if (!(v.bytes instanceof Uint8Array) || v.bytes[3] !== 100) throw new Error('bytes=' + v.bytes);
if (!(v.floats instanceof Float32Array) || v.floats[0] !== 1.75) throw new Error('floats=' + v.floats);
if (!(v.doubles instanceof Float64Array) || v.doubles[1] !== 5.5) throw new Error('doubles=' + v.doubles);
if (v.inner.x !== -25 || v.inner.y !== 50010 || v.inner.ratio !== 3.0) {
  throw new Error('inner=' + v.inner.x + ',' + v.inner.y + ',' + v.inner.ratio);
}

const sretPtr = 2048;
loaded.makeFrame(7, sretPtr);
const out = new FrameStateView(loaded.memory, sretPtr);
if (out.flag !== true || out.tiny !== -42 || out.byte !== 200) throw new Error('sret narrow fields');
if (out.counter !== 70 || out.mask !== 0xDEADBEEF) throw new Error('sret 32-bit fields');
if (out.ts !== -9000000000000n || out.seq !== 18000000000000000000n) throw new Error('sret 64-bit fields');
if (out.gain !== 3.5) throw new Error('sret gain=' + out.gain);
if (Array.from(out.samples).join(',') !== '7,8,9,10') throw new Error('sret samples=' + out.samples);
if (Array.from(out.bytes).join(',') !== '10,20,30,40') throw new Error('sret bytes=' + out.bytes);
if (out.floats[0] !== 1.5 || out.floats[1] !== -2.5) throw new Error('sret floats=' + out.floats);
if (out.doubles[0] !== 10.25 || out.doubles[1] !== -20.75) throw new Error('sret doubles=' + out.doubles);
if (out.inner.x !== -12 || out.inner.y !== 40000 || out.inner.ratio !== 1.25) throw new Error('sret inner');

// Growing memory detaches the previous ArrayBuffer; existing views must stay valid.
loaded.memory.grow(1);
out.counter = 999;
if (out.counter !== 999 || out.samples[0] !== 7) throw new Error('view broke after memory.grow');
"#,
    );
}

#[test]
fn scalar_only_module_emits_no_view_classes_and_preserves_loader() {
    let src = "function add(a: Int, b: Int) returns Int\n  effects none\ndo\n  return a + b\nend\n";
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile scalar module");
    assert!(!artifact.js_loader.contains("_salViewPtr"), "unexpected view helper:\n{}", artifact.js_loader);
    assert!(!artifact.js_loader.contains("export class "), "unexpected view class:\n{}", artifact.js_loader);

    if node_available() {
        run_node_wasm_with_loader(
            &artifact.bytes,
            &artifact.js_loader,
            false,
            "if (loaded.add(19, 23) !== 42n) throw new Error('add failed');\n\
             if (Object.keys(loaded.views).length !== 0) throw new Error('expected empty views');",
        );
    }
}

#[test]
fn record_view_handles_nested_record_array_and_wide_ints() {
    let src = r#"
record Point
  x: Int32
  y: Int32
end

record Poly
  pts: Array<Point, 3>
  lo: Int128
  hi: UInt128
end

function shiftPoly(edit p: Poly, dx: Int32) returns Int128
  effects none
do
  var pt = arrayGet(p.pts, 1)
  pt.x = pt.x + dx
  arraySet(edit p.pts, 1, pt)
  p.lo = p.lo - (100 as Int128)
  p.hi = p.hi + (200 as UInt128)
  return p.lo
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile poly module");
    assert!(artifact.js_loader.contains("export class PointView"));
    assert!(artifact.js_loader.contains("export class PolyView"));

    if !node_available() {
        return;
    }
    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        r#"
const p = new mod.PolyView(loaded.memory, 1024);
p.pts[0].x = 1; p.pts[0].y = 2;
p.pts[1].x = 10; p.pts[1].y = 20;
p.pts[2].x = 30; p.pts[2].y = 40;
p.lo = -(1n << 100n);
p.hi = (1n << 120n) + 7n;

const ret = loaded.shiftPoly(1024, 5);
if (ret !== -(1n << 100n) - 100n) throw new Error('wide return mismatch: ' + ret);
if (p.pts[1].x !== 15 || p.pts[1].y !== 20) throw new Error('nested array elem mismatch');
if (p.lo !== -(1n << 100n) - 100n) throw new Error('lo mismatch: ' + p.lo);
if (p.hi !== (1n << 120n) + 207n) throw new Error('hi mismatch: ' + p.hi);
"#,
    );
}

#[test]
fn record_view_rejects_misaligned_and_immutable_ptr() {
    let artifact = compile_module_wasm(&check_sal(RECORD_VIEWS_SAL)).expect("compile record views");
    if !node_available() {
        return;
    }
    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        r#"
const { FrameStateView, InnerView } = mod;
if (FrameStateView.ALIGN <= 1 || InnerView.ALIGN <= 1) throw new Error('expected ALIGN > 1');
for (const bad of [1, 2, 3, FrameStateView.ALIGN - 1]) {
  let ok = false;
  try { new FrameStateView(loaded.memory, bad); } catch (e) { ok = e instanceof RangeError; }
  if (!ok) throw new Error('expected RangeError for misaligned ptr=' + bad);
}
const v = new FrameStateView(loaded.memory, 1024);
if (v.ptr !== 1024 || v._memory !== loaded.memory) throw new Error('getters mismatch');
let ptrThrew = false;
try { (() => { 'use strict'; v.ptr = 0; })(); } catch (e) { ptrThrew = e instanceof TypeError; }
if (!ptrThrew || v.ptr !== 1024) throw new Error('v.ptr = 0 must throw TypeError in strict mode');
let memThrew = false;
try { (() => { 'use strict'; v._memory = null; })(); } catch (e) { memThrew = e instanceof TypeError; }
if (!memThrew || v._memory !== loaded.memory) throw new Error('v._memory = null must throw TypeError in strict mode');
v.ptr = 0;
if (v.ptr !== 1024) throw new Error('sloppy assignment must not mutate ptr');
"#,
    );
}

#[test]
fn record_data_avoids_global_dataview_shadow_and_canonicalizes_bool() {
    let src = r#"
record Data
  x: Int32
end

record Point
  y: Int32
end

function bumpData(edit d: Data, edit p: Point, flag: Bool) returns Int128
  effects none
do
  d.x = d.x + 1
  if not flag
    p.y = p.y + 10
  else
    p.y = p.y + 20
  end
  return (d.x as Int128) * 1000000000000 + (p.y as Int128)
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile Data + Point");
    assert!(!artifact.js_loader.contains("export class DataView "), "DataView must not be shadowed");
    assert!(artifact.js_loader.contains("new globalThis.DataView("), "expected globalThis.DataView");
    if !node_available() {
        return;
    }
    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        r#"
if (mod.DataView !== undefined) throw new Error('module must not export bare DataView');
const DataCls = loaded.views.Data;
if (typeof DataCls !== 'function' || DataCls === globalThis.DataView) throw new Error('bad Data view');
const d = new DataCls(loaded.memory, 1024);
const p = new mod.PointView(loaded.memory, 1040);
d.x = 5;
p.y = 7;
if (loaded.bumpData(1024, 1040, true) !== 6000000000027n) throw new Error('bool true failed');
if (loaded.bumpData(1024, 1040, false) !== 7000000000037n) throw new Error('bool false failed');
if (loaded.bumpData(1024, 1040, 2) !== 8000000000057n) throw new Error('bool 2 not canonicalized');
if (d.x !== 8 || p.y !== 57) throw new Error('view fields mismatch after bumpData');
"#,
    );
}

#[test]
fn rodata_is_protected_from_views_and_sret_outptr() {
    let src = r#"
record Pair
  a: Int32
  b: Int32
end

function lookupPair(i: Int) returns Pair
  effects none
do
  let table: Array<Int32, 4> = [11, 22, 33, 44]
  let v = arrayGet(table, i)
  return Pair(a: v, b: v * 2)
end
"#;
    let artifact = compile_module_wasm(&check_sal(src)).expect("compile rodata pair");
    if !node_available() {
        return;
    }
    run_node_wasm_with_loader(
        &artifact.bytes,
        &artifact.js_loader,
        false,
        r#"
const expectRange = (label, fn) => {
  let ok = false;
  try { fn(); } catch (e) { ok = e instanceof RangeError; }
  if (!ok) throw new Error('expected RangeError for ' + label);
};
loaded.lookupPair(2, 1024);
const okView = new mod.PairView(loaded.memory, 1024);
if (okView.a !== 33 || okView.b !== 66) throw new Error('valid sret/view mismatch');
for (const bad of [65532, 65536, 65540, 65600]) {
  expectRange('outPtr=' + bad, () => loaded.lookupPair(0, bad));
}
for (const bad of [65532, 65536, 65540, 65548]) {
  expectRange('PairView=' + bad, () => new mod.PairView(loaded.memory, bad));
}
const edgeBelow = new mod.PairView(loaded.memory, 65528);
if (edgeBelow.ptr !== 65528) throw new Error('edge below rodata failed');
loaded.memory.grow(1);
const aboveRodata = new mod.PairView(loaded.memory, 131072);
aboveRodata.a = 99;
if (aboveRodata.a !== 99) throw new Error('grown buffer view above rodata failed');
loaded.lookupPair(0, 1024);
if (okView.a !== 11 || okView.b !== 22) throw new Error('rodata corrupted');
"#,
    );
}

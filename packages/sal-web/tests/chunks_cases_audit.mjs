// Blind-audit regressions: manifest-aware chunk loader, `.wasm.mjs` bridges, cache/prefetch hygiene,
// island `update` handles.
import assert from "node:assert/strict";
import { createChunkLoader, createIslandRegistry } from "../islands.mjs";
import { tick } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function files(map) {
  const calls = [];
  const fn = async (url) => {
    calls.push(url);
    if (!Object.hasOwn(map, url)) return { ok: false, status: 404 };
    const body = map[url];
    return { ok: true, status: 200, json: async () => JSON.parse(body), arrayBuffer: async () => new TextEncoder().encode(body).buffer };
  };
  fn.calls = calls;
  return fn;
}

const rawWasm = () => {
  const seen = [];
  return { seen, instantiate: async (buf, imp) => { seen.push(imp); return { instance: { exports: { raw: buf.byteLength } }, module: {} }; } };
};

function bridges() {
  const imported = [];
  const importImpl = async (href) => {
    imported.push(href);
    return { instantiateSal: async (bytes, imp) => ({ exports: { via: href, len: bytes.length, isU8: bytes instanceof Uint8Array, imp } }) };
  };
  return { imported, importImpl };
}

test("chunks map: logical name -> bridge instantiateSal; detached loadChunk; raw without bridge", async () => {
  const f = files({ "https://app.example/chunks/breaker.wasm": "WASM", "https://app.example/plain.wasm": "PLAIN" });
  const { imported, importImpl } = bridges();
  const wasm = rawWasm();
  const L = createChunkLoader({
    fetchImpl: f, importImpl, instantiateImpl: wasm, baseHref: "https://app.example/",
    chunks: { breaker: { wasm: "./chunks/breaker.wasm", bridge: "./chunks/breaker.wasm.mjs" } },
  });
  const { loadChunk, loadWasmChunk } = L; // detached: no `this`
  const a = await loadChunk("breaker");
  assert.deepEqual([a.exports.via, a.exports.len, a.exports.isU8], ["https://app.example/chunks/breaker.wasm.mjs", 4, true]);
  assert.equal(await loadWasmChunk("/chunks/breaker.wasm"), a, "wasm URL finds the same bridged entry");
  assert.equal(wasm.seen.length, 0, "bridged chunks never use raw WebAssembly.instantiate");
  assert.equal((await loadChunk("/plain.wasm")).exports.raw, 5);
  assert.equal(wasm.seen.length, 1);
  assert.deepEqual(imported, ["https://app.example/chunks/breaker.wasm.mjs"]);
});

test("manifestUrl: web-manifest.json loads on demand, paths relative to the manifest", async () => {
  const manifest = JSON.stringify({ format: 1, chunks: { mini: { wasm: "chunks/mini.wasm", loader: "chunks/mini.wasm.mjs" }, evil: { wasm: "https://evil.example/x.wasm" } } });
  const f = files({ "https://app.example/app/web-manifest.json": manifest, "https://app.example/app/chunks/mini.wasm": "MINI!" });
  const { imported, importImpl } = bridges();
  const L = createChunkLoader({ fetchImpl: f, importImpl, instantiateImpl: rawWasm(), baseHref: "https://app.example/app/index.html", manifestUrl: "./web-manifest.json" });
  assert.equal(f.calls.length, 0, "manifest is lazy");
  const [m1, m2] = await Promise.all([L.loadChunk("mini"), L.loadChunk("mini")]);
  assert.equal(m1, m2);
  assert.equal(m1.exports.len, 5);
  assert.deepEqual(imported, ["https://app.example/app/chunks/mini.wasm.mjs"]);
  assert.equal(f.calls.filter((u) => u.endsWith("web-manifest.json")).length, 1);
  await assert.rejects(L.loadChunk("evil"));
  await assert.rejects(L.loadChunk("nope"));
  assert.equal(f.calls.some((u) => u.includes("evil.example")), false, "unsafe manifest entries are dropped");
});

test("extraImports bypass the cache; prefetched bytes are released; .mjs prefetch never executes", async () => {
  const f = files({ "https://app.example/n.wasm": "NN", "https://app.example/isl.mjs": "export {}" });
  const wasm = rawWasm();
  let imports = 0;
  const L = createChunkLoader({ fetchImpl: f, instantiateImpl: wasm, importImpl: async () => { imports += 1; return {}; }, baseHref: "https://app.example/", imports: { env: { base: 1 } } });
  const plain = await L.loadWasmChunk("/n.wasm");
  const custom = await L.loadWasmChunk("/n.wasm", { host: { f: 1 } });
  assert.notEqual(custom, plain, "custom imports are not served from the shared cache");
  assert.deepEqual(Object.keys(wasm.seen.at(-1)).sort(), ["env", "host"]);
  assert.equal(L.evictChunk("/n.wasm"), true);
  const count = () => f.calls.filter((u) => u.endsWith("/n.wasm")).length;
  const before = count();
  assert.equal(await L.prefetchChunk("/n.wasm"), true);
  await L.loadWasmChunk("/n.wasm", { host: {} });
  assert.equal(count(), before + 1, "prefetched bytes reused once");
  await L.loadWasmChunk("/n.wasm", { host: {} });
  assert.equal(count(), before + 2, "then released (refetched)");
  assert.equal(await L.prefetchChunk("/isl.mjs"), true);
  assert.equal(imports, 0, "prefetch must not execute a module");
  assert.equal(f.calls.filter((u) => u.endsWith("/isl.mjs")).length, 1);
});

test("island handles: { update, unmount } gets props on keep, cleanup exactly once", async () => {
  const log = [];
  const reg = createIslandRegistry({
    chart: (_el, ctx) => { log.push(`mount:${ctx.value}`); return { update: (n) => log.push(`update:${n.value}`), unmount: () => log.push("unmount") }; },
    slow: async () => { await tick(); return { update: (n) => log.push(`slow:${n.value}`) }; },
  });
  const el = {}, el2 = {};
  await reg.mount(el, { island: "chart", value: "a" });
  assert.equal(reg.update(el, { k: "island", island: "chart", value: "b" }), true);
  const pending = reg.mount(el2, { island: "slow" });
  reg.update(el2, { value: "x" });
  reg.update(el2, { value: "y" });
  await pending;
  reg.unmount(el);
  reg.unmount(el);
  assert.equal(reg.update(el, { value: "z" }), false, "no update after unmount");
  assert.deepEqual(log, ["mount:a", "update:b", "slow:y", "unmount"]);
});

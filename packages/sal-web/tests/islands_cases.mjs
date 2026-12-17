// Lazy chunk loader + island registry cases.
import assert from "node:assert/strict";
import { createChunkLoader, createIslandRegistry } from "../islands.mjs";
import { settle, tick } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function mockWasm() {
  const stats = { streaming: 0, bytes: 0 };
  return {
    stats,
    instantiateStreaming: async (resp) => { stats.streaming += 1; if ((await resp).nostream) throw new Error("mime"); return { instance: { exports: { tag: "s" } }, module: {} }; },
    instantiate: async () => { stats.bytes += 1; return { instance: { exports: { tag: "b" } }, module: {} }; },
  };
}

function chunkFetch(extra = {}) {
  const calls = [];
  const fn = async (url) => {
    calls.push(url);
    await tick();
    if (url.endsWith("/missing.wasm")) return { ok: false, status: 404 };
    const resp = { ok: true, status: 200, nostream: Boolean(extra.nostream), arrayBuffer: async () => new ArrayBuffer(8) };
    resp.clone = () => resp;
    return resp;
  };
  fn.calls = calls;
  return fn;
}

test("chunk loader dedupes, caches, falls back, prefetches once, evicts, blocks unsafe", async () => {
  const wasm = mockWasm();
  const f = chunkFetch();
  const L = createChunkLoader({ fetchImpl: f, instantiateImpl: wasm, baseHref: "https://app.example/" });
  const [a, b] = await Promise.all([L.loadWasmChunk("/play.wasm"), L.loadWasmChunk("https://app.example/play.wasm")]);
  assert.equal(a, b);
  assert.equal(f.calls.length, 1);
  assert.equal(wasm.stats.streaming, 1);
  assert.equal(await L.loadWasmChunk("./play.wasm"), a, "cached");
  assert.equal(f.calls.length, 1);
  await assert.rejects(L.loadWasmChunk("/missing.wasm"));
  await assert.rejects(L.loadWasmChunk("/missing.wasm"));
  assert.equal(f.calls.length, 3, "failures are not cached");
  for (const u of ["https://evil.example/x.wasm", "javascript:1", "data:application/wasm,AA", "//evil.example/a.wasm"]) {
    assert.throws(() => L.loadWasmChunk(u), /unsafe chunk/);
  }
  assert.equal(await L.prefetchChunk("/next.wasm"), true);
  assert.equal(await L.prefetchChunk("/next.wasm"), true);
  assert.equal(f.calls.filter((u) => u.endsWith("/next.wasm")).length, 1, "prefetch once");
  const n = await L.loadWasmChunk("/next.wasm");
  assert.equal(n.exports.tag, "b", "prefetched bytes instantiate without refetch");
  assert.equal(f.calls.filter((u) => u.endsWith("/next.wasm")).length, 1);
  assert.equal(L.evictChunk("/play.wasm"), true);
  assert.notEqual(await L.loadWasmChunk("/play.wasm"), a);
  assert.equal(await L.prefetchChunk("https://evil.example/x.wasm"), false);
  const fb = createChunkLoader({ fetchImpl: chunkFetch({ nostream: true }), instantiateImpl: wasm, baseHref: "https://app.example/" });
  assert.equal((await fb.loadWasmChunk("/x.wasm")).exports.tag, "b", "arrayBuffer fallback");
  const imported = [];
  const M = createChunkLoader({ importImpl: async (h) => { imported.push(h); return { mount: () => {} }; }, baseHref: "https://app.example/" });
  await Promise.all([M.loadModuleChunk("/isl.mjs"), M.loadModuleChunk("/isl.mjs")]);
  assert.deepEqual(imported, ["https://app.example/isl.mjs"]);
});

test("island registry mounts, cleans up on unmount and on unmount-during-mount", async () => {
  const log = [];
  const timers = new Set();
  const reg = createIslandRegistry({
    clock: (el, ctx) => { const t = setInterval(() => {}, 1000); timers.add(t); log.push(`mount:${ctx.id}`); return () => { clearInterval(t); timers.delete(t); log.push("cleanup"); }; },
    slow: async () => { await settle(2); log.push("slow-mounted"); return { destroy: () => log.push("slow-cleanup") }; },
  });
  const el = {}, el2 = {};
  assert.equal(await reg.mount(el, { island: "clock", id: "c1" }), true);
  assert.equal(reg.size, 1);
  assert.equal(reg.unmount(el), true);
  assert.equal(reg.unmount(el), false, "cleanup runs once");
  assert.equal(timers.size, 0);
  const early = reg.mount(el2, { island: "slow" });
  reg.unmount(el2);
  assert.equal(await early, false, "unmount before mounter starts skips it");
  const p = reg.mount(el2, { island: "slow" });
  await tick();
  reg.unmount(el2);
  assert.equal(await p, false);
  assert.deepEqual(log, ["mount:c1", "cleanup", "slow-mounted", "slow-cleanup"]);
  await reg.mount(el, { island: "clock", id: "c2" });
  await reg.mount(el, { island: "clock", id: "c3" });
  assert.equal(timers.size, 1, "remount cleans previous");
  reg.unmountAll();
  assert.equal(timers.size, 0);
  assert.equal(reg.size, 0);
  const errs = [];
  const chunks = createChunkLoader({ importImpl: async () => ({ mount: (e, ctx) => { e.mounted = ctx.value; return () => { e.mounted = null; }; } }), baseHref: "https://app.example/" });
  const reg2 = createIslandRegistry({}, { chunkLoader: chunks, onError: (e) => errs.push(e) });
  const el3 = {};
  assert.equal(await reg2.mount(el3, { island: "chart", chunk: "/chart.mjs", value: "v" }), true);
  assert.equal(el3.mounted, "v");
  reg2.unmount(el3);
  assert.equal(el3.mounted, null);
  assert.equal(await reg2.mount({}, { island: "ghost" }), false);
  assert.equal(errs.length, 1);
  assert.throws(() => reg2.register("bad name", () => {}));
});

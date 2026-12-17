// sal-gpu built-in island: registry resolution, in-place `update(props)`, patcher keeps the island.
import assert from "node:assert/strict";
import { ACT } from "../gpu.mjs";
import { createIslandRegistry, isConfigChunk } from "../islands.mjs";
import { patchTree } from "../dom.mjs";
import { GpuDoc, PARAMS_PTR, mockEnv, mockGl, mockSim } from "./gpu_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });
const FILES = { "horizon.glsl": "void main(){}", "aurora.glsl": "void main(){}" };
const cfg = (extra = {}) => JSON.stringify({ shader: "horizon", sim: "sim", paramsPtr: "simParams", ...extra });
const flush = () => new Promise((r) => setTimeout(r, 0));

function world() {
  const gl = mockGl("webgl");
  const doc = new GpuDoc({ webgl: () => gl.gl });
  const el = doc.body.appendChild(doc.createElement("div"));
  const m = mockEnv({ navigator: {} }, FILES), sim = mockSim(), loads = [];
  const loader = { lookupChunk: () => null, loadWasmChunk: async (u) => { loads.push(u); return { exports: sim.exports }; } };
  return { gl, doc, el, m, sim, loads, loader };
}

test("isConfigChunk: JSON config vs chunk URLs", () => {
  for (const c of [cfg(), " {\"a\":1}"]) assert.equal(isConfigChunk(c), true);
  for (const c of ["./x.wasm", "", null, "chart.mjs"]) assert.equal(isConfigChunk(c), false);
});

test("registry resolves built-in `sal-gpu` (JSON chunk = config, sim via the chunk loader)", async () => {
  const { el, m, sim, loads, loader } = world();
  const reg = createIslandRegistry({}, { chunkLoader: loader, env: m.env, onError: (e) => m.errors.push(e) });
  assert.equal(await reg.mount(el, { island: "sal-gpu", chunk: cfg() }), true);
  assert.deepEqual(loads, ["./sim.wasm"]);
  assert.deepEqual(m.fetched, ["./shaders/horizon.glsl"]);
  assert.equal(sim.named("init").length, 1);
  assert.deepEqual(m.errors, []);
  reg.unmount(el);
  assert.equal(el.childNodes.length, 0);
  const { memory, ...wrapped } = sim.exports; // `.wasm.mjs` bridge exposes memory on `instance`, not `exports`
  loader.loadWasmChunk = async () => ({ exports: wrapped, instance: { exports: { memory } } });
  assert.equal(await reg.mount(el, { island: "sal-gpu", chunk: cfg() }), true);
  reg.unmount(el);
});

test("a registered handler overrides the built-in; custom builtins are injectable", async () => {
  const { el } = world();
  const seen = [];
  const reg = createIslandRegistry({ "sal-gpu": (_el, ctx) => { seen.push(["handler", ctx.chunk]); } }, { builtins: { x: async () => () => {} } });
  await reg.mount(el, { island: "sal-gpu", chunk: cfg() });
  assert.deepEqual(seen, [["handler", cfg()]]);
  const reg2 = createIslandRegistry({}, { builtins: { "sal-gpu": async () => (_el, ctx) => { seen.push(["builtin", ctx.chunk]); } } });
  assert.equal(await reg2.mount(el, { island: "sal-gpu", chunk: cfg() }), true, "no chunk loader needed for a config chunk");
  assert.deepEqual(seen.at(-1), ["builtin", cfg()]);
});

test("update(props) applies preset/flags/actionSeq in place: same canvas, context and sim", async () => {
  const { gl, doc, el, m, sim, loader } = world();
  const reg = createIslandRegistry({}, { chunkLoader: loader, env: m.env });
  await reg.mount(el, { island: "sal-gpu", chunk: cfg() });
  const canvas = el.firstChild;
  m.step(16);
  assert.equal(reg.update(el, { island: "sal-gpu", chunk: cfg({ preset: 3, flags: 1 }) }), true);
  await flush();
  assert.deepEqual(sim.named("action").at(-1).slice(0, 4), ["action", ACT.PRESET, 3, 1]);
  reg.update(el, { island: "sal-gpu", chunk: cfg({ preset: 3, flags: 1, action: 2, actionSeq: 1 }) });
  await flush();
  assert.deepEqual(sim.named("action").at(-1).slice(0, 4), ["action", ACT.HUD + 2, 1, 3]);
  m.step(16);
  const ctrl = gl.named("uniform4fv").filter((c) => c[1]?.name === "u_ctrl").at(-1)[2];
  assert.deepEqual([ctrl[1], ctrl[2]], [3, 1]);
  assert.equal(el.firstChild, canvas, "no remount");
  assert.deepEqual([doc.canvases.length, gl.gl.lost], [1, 0], "same canvas + live context");
  assert.equal(sim.named("init").length, 1);
  reg.update(el, { island: "sal-gpu", chunk: cfg({ shader: "aurora" }) }); // structural: rebuild pipeline only
  await flush(); await flush();
  assert.equal(m.fetched.at(-1), "./shaders/aurora.glsl");
  assert.equal(sim.named("init").length, 1, "sim kept across a shader swap");
  m.step(16);
  assert.ok(gl.named("drawArrays").length >= 3);
  reg.unmountAll();
  assert.equal(m.frames.length, 0);
});

test("patchTree keeps a sal-gpu island whose JSON config changes (update, never remount)", () => {
  const doc = new GpuDoc();
  const root = doc.body.appendChild(doc.createElement("div"));
  const log = [];
  const ctx = { onIslandMount: () => log.push("mount"), onIslandUpdate: (_e, n) => log.push(`update:${JSON.parse(n.chunk).preset}`), onIslandUnmount: () => log.push("unmount") };
  const tree = (preset) => ({ k: "stack", c: [{ k: "island", island: "sal-gpu", chunk: cfg({ preset }) }, { k: "text", text: "SAL" }] });
  patchTree(root, null, tree(0), ctx);
  const el = root.firstChild.firstChild;
  patchTree(root, null, tree(1), ctx);
  patchTree(root, null, tree(2), ctx);
  assert.equal(root.firstChild.firstChild, el);
  assert.equal(el.getAttribute("data-sal-island"), "sal-gpu");
  assert.deepEqual(log, ["mount", "update:1", "update:2"]);
  patchTree(root, null, { k: "stack", c: [{ k: "island", island: "sal-gpu", chunk: "./other.wasm" }] }, ctx);
  assert.deepEqual(log.slice(3), ["unmount", "mount"], "config -> URL chunk still remounts");
});

test("i64 sim exports get BigInt args; telemetry updates [data-sal-id=gpu-tele] + attribute every 500ms", async () => {
  const { el, doc, m, loader } = world();
  const sim = mockSim({ i64: true });
  loader.loadWasmChunk = async () => ({ exports: sim.exports });
  const tele = doc.createElement("span");
  doc.byId.set("gpu-tele", tele);
  const reg = createIslandRegistry({}, { chunkLoader: loader, env: m.env });
  await reg.mount(el, { island: "sal-gpu", chunk: cfg({ paramsPtr: PARAMS_PTR }) });
  assert.deepEqual(sim.named("init")[0].slice(0, 3), ["init", 200n, 100n]);
  for (let i = 0; i < 40; i += 1) m.step(16);
  assert.match(tele.textContent, /^webgl \d+fps 200x100$/);
  assert.equal(el.getAttribute("data-sal-gpu-stats"), tele.textContent);
  assert.ok(doc.events.length >= 2 && doc.events.length <= 3, `throttled events: ${doc.events.length}`);
  assert.equal(doc.events[0].type, "sal-gpu-stats");
  reg.unmountAll();
});

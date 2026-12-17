// sal-gpu renderer cases: WebGPU path, automatic WebGL fallback, points mode, clean unmount.
import assert from "node:assert/strict";
import { mountSalGpu } from "../gpu.mjs";
import { splitGlsl } from "../gpu_webgl.mjs";
import { GpuDoc, PARAMS_PTR, TEX_PTR, VERTS_PTR, mockEnv, mockGl, mockSim, mockWebGpu } from "./gpu_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });
const FILES = { "horizon.wgsl": "@fragment fn fs_main() {}", "horizon.glsl": "precision mediump float;void main(){}",
  "galaxy.wgsl": "@vertex fn vs_main() {} @fragment fn fs_main() {}", "galaxy.glsl": "void main(){}\n#pragma sal-fragment\nvoid main(){}" };
const cfg = (extra) => JSON.stringify({ shader: "horizon", paramsPtr: PARAMS_PTR, ...extra });

async function setup({ gpu = null, adapter = true, compileError = false, config = {}, sim = mockSim() } = {}) {
  const g = mockWebGpu({ adapter, compileError }), gl = mockGl();
  const doc = new GpuDoc({ webgpu: () => g.context, webgl2: () => gl.gl });
  const el = doc.body.appendChild(doc.createElement("div"));
  const m = mockEnv({ navigator: gpu === false ? {} : { gpu: g.gpu } }, FILES);
  const inst = await mountSalGpu(el, { chunk: cfg(config), exports: sim.exports, env: m.env });
  return { g, gl, doc, el, m, sim, inst };
}

test("sal-gpu WebGPU: fetches .wgsl, writes 76 uniform floats + params straight from WASM memory", async () => {
  const { g, el, m, sim, inst } = await setup({ config: { texPtr: TEX_PTR, texW: 4, texH: 2, preset: 2, flags: 5 } });
  assert.equal(inst.backend, "webgpu");
  assert.deepEqual(m.fetched, ["./shaders/horizon.wgsl"]);
  assert.deepEqual(sim.named("init")[0].slice(0, 3), ["init", 200, 100]);
  assert.equal(el.childNodes.length, 1);
  assert.equal(el.firstChild.className, "sal-gpu-canvas");
  assert.ok(el.classList.contains("sal-gpu-stage"));
  m.step(16);
  assert.equal(sim.named("step").length, 1);
  const w = g.writes[0];
  assert.equal(w.size, 304);
  const u = new Float32Array(w.data, w.dataOff, 76);
  assert.deepEqual([u[1], u[5], u[6], u[7]], [2, 2, 5, 1]); // aspect, preset, flags, dpr
  assert.equal(u[8], 0.5); assert.equal(u[71], 63.5);
  assert.deepEqual([...u.subarray(72, 76)], [200, 100, Math.fround(1 / 200), Math.fround(1 / 100)]); // u_view
  const t = g.textures[0];
  assert.equal(t.data.buffer, sim.memory.buffer, "texture uploads straight from WASM memory");
  assert.deepEqual([t.data.byteOffset, t.data.length, t.layout.bytesPerRow], [TEX_PTR, 32, 16]);
  assert.ok(g.log.some(([k, f]) => k === "texture" && f === "rgba8unorm"));
  assert.deepEqual(g.passes[0].ops.find((o) => o[0] === "draw"), ["draw", 3]);
  m.step(16); m.step(16);
  assert.equal(g.writes.length, 3, "one uniform write per frame");
  inst.unmount();
  assert.equal(el.childNodes.length, 0, "canvas removed");
  assert.ok(g.buffers.every((b) => b.destroyed));
  assert.equal(g.destroyed, 1);
  assert.equal(g.context.configured, null);
  assert.equal(m.frames.length, 0, "no rAF left");
  assert.ok(!el.classList.contains("sal-gpu-stage"));
  inst.unmount(); // idempotent
});

test("sal-gpu WebGPU points: instance vertex buffer from WASM memory, fade trails, additive draw", async () => {
  const { g, m, sim, inst } = await setup({ config: { shader: "galaxy", mode: "points", vertsPtr: VERTS_PTR, vertsCount: 8 } });
  m.step(16);
  const v = g.writes.find((x) => x.size === 128);
  assert.ok(v && v.data === sim.memory.buffer && v.dataOff === VERTS_PTR);
  assert.deepEqual(g.log.filter((l) => l[0] === "pipeline").map((l) => l[1]).sort(), ["blit", "fade", "fs_main"]);
  assert.ok(g.passes.some((p) => p.ops.some((o) => o[0] === "draw" && o[1] === 6 && o[2] === 8)));
  assert.ok(g.passes.some((p) => p.ops.some((o) => o[0] === "blend")));
  inst.unmount();
});

for (const [label, opts] of [["navigator.gpu absent", { gpu: false }], ["requestAdapter() null", { adapter: false }], ["WGSL compile error", { compileError: true }]]) {
  test(`sal-gpu falls back to WebGL when ${label}`, async () => {
    const { gl, doc, el, m, inst } = await setup(opts);
    assert.equal(inst.backend, "webgl2");
    assert.equal(m.fetched.at(-1), "./shaders/horizon.glsl");
    if (opts.compileError) assert.equal(doc.canvases.length, 2, "fresh canvas after a WebGPU failure");
    m.step(16);
    const params = gl.named("uniform4fv").find((c) => c[1]?.name?.startsWith("u_params"));
    assert.equal(params[2].length, 64);
    assert.equal(params[2][0], 0.5);
    assert.ok(gl.named("drawArrays").some((c) => c[1] === gl.gl.TRIANGLES && c[3] === 3));
    inst.unmount();
    assert.equal(el.childNodes.length, 0);
    assert.equal(gl.gl.lost, 1);
    assert.equal(gl.named("deleteProgram").length, 1);
    assert.equal(m.frames.length, 0);
  });
}

test("sal-gpu WebGL points + texture: bufferSubData verts, texSubImage2D, POINTS, blend fade", async () => {
  const { gl, sim, m, inst } = await setup({ gpu: false, config: { shader: "galaxy", mode: "points", vertsPtr: VERTS_PTR, vertsCount: 8, texPtr: TEX_PTR, texW: 2, texH: 2 } });
  m.step(16);
  const sub = gl.named("bufferSubData")[0];
  assert.equal(sub[3].buffer, sim.memory.buffer); assert.equal(sub[3].byteOffset, VERTS_PTR); assert.equal(sub[3].length, 32);
  assert.equal(gl.named("texSubImage2D")[0][9].byteOffset, TEX_PTR);
  assert.ok(gl.named("drawArrays").some((c) => c[1] === gl.gl.POINTS && c[3] === 8));
  assert.equal(gl.named("blendColor")[0][4], 0.9);
  inst.unmount();
  assert.equal(gl.named("deleteProgram").length, 2, "points + fade programs");
});

test("splitGlsl: fragment-only gets a matching host vertex shader; points require the pragma", () => {
  assert.match(splitGlsl("#version 300 es\nvoid main(){}", "fragment").vs, /^#version 300 es/);
  assert.match(splitGlsl("void main(){}", "fragment").vs, /^attribute vec2 a_pos/);
  assert.deepEqual(splitGlsl("A\n#pragma sal-fragment\nB", "points"), { vs: "A", fs: "B" });
  assert.throws(() => splitGlsl("void main(){}", "points"), /pragma/);
});

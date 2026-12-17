// sal-gpu WebGPU renderer for `./shaders/<shader>.wgsl`. Zero deps, ES2022.
// Shader contract (entry points `vs_main` + `fs_main`):
//   struct SalUniforms { u_meta: vec4f, u_ctrl: vec4f, u_params: array<vec4f, 16>, u_view: vec4f };
//   @group(0) @binding(0) var<uniform> sal_uni: SalUniforms; // meta = (time, aspect, mx, my), ctrl = (down, preset,
//                                                          // flags, dpr), view = (w, h, 1/w, 1/h) canvas pixels
//   @group(0) @binding(1) var sal_samp: sampler;           // only when texW > 0 && texH > 0
//   @group(0) @binding(2) var sal_tex: texture_2d<f32>;    // rgba8unorm, uploaded from WASM memory
// Fragment mode draws one full-screen triangle (`draw(3)`). Points mode binds `@location(0) vec4f`
// per instance (stride 16, from `vertsPtr`) and draws `6` vertices x `vertsCount` instances additively.
import { createGpuTrails } from "./gpu_points.mjs";

const BUF = { VERTEX: 0x20, UNIFORM: 0x40, COPY_DST: 0x08 };
const TEX = { COPY_DST: 0x02, TEXTURE_BINDING: 0x04 };
const STAGE = { VERTEX: 0x1, FRAGMENT: 0x2 };
const ADD = { srcFactor: "one", dstFactor: "one", operation: "add" };

/** `#rrggbb` -> GPUColor (fallback near-black). */
export function parseColor(hex) {
  const m = /^#?([0-9a-f]{6})$/i.exec(String(hex ?? "").trim());
  const n = m ? parseInt(m[1], 16) : 0x020307;
  return { r: ((n >> 16) & 255) / 255, g: ((n >> 8) & 255) / 255, b: (n & 255) / 255, a: 1 };
}

/** Request adapter + device + `webgpu` context; null when WebGPU is unavailable. */
export async function openWebGpu(gpu, canvas) {
  if (!gpu || typeof gpu.requestAdapter !== "function") return null;
  const adapter = await gpu.requestAdapter({ powerPreference: "high-performance" });
  if (!adapter) return null;
  const device = await adapter.requestDevice();
  if (!device) return null;
  const context = canvas.getContext("webgpu");
  if (!context) { device.destroy?.(); return null; }
  return { gpu, adapter, device, context };
}

/** Build the renderer `{ backend, frame(w, h), dispose() }`; throws on WGSL compile errors. */
export async function createWebGpu(handle, code, sim, uni) {
  const { gpu, device, context } = handle;
  const props = sim.props, points = props.mode === "points";
  const format = gpu.getPreferredCanvasFormat?.() ?? "bgra8unorm";
  context.configure({ device, format, alphaMode: "opaque" });
  const module = device.createShaderModule({ code });
  const info = await module.getCompilationInfo?.();
  const errs = (info?.messages ?? []).filter((m) => m.type === "error");
  if (errs.length) throw new Error(`sal-gpu: WGSL compile failed: ${errs.map((m) => m.message).join("; ")}`);
  const tw = Number(props.texW) | 0, th = Number(props.texH) | 0, hasTex = tw > 0 && th > 0;
  const count = Number(props.vertsCount) | 0;
  const ubuf = device.createBuffer({ size: uni.byteLength, usage: BUF.UNIFORM | BUF.COPY_DST });
  const layoutEntries = [{ binding: 0, visibility: STAGE.VERTEX | STAGE.FRAGMENT, buffer: { type: "uniform" } }];
  const entries = [{ binding: 0, resource: { buffer: ubuf } }];
  let tex = null, vbuf = null;
  if (hasTex) {
    tex = device.createTexture({ size: [tw, th], format: "rgba8unorm", usage: TEX.COPY_DST | TEX.TEXTURE_BINDING });
    layoutEntries.push({ binding: 1, visibility: STAGE.FRAGMENT, sampler: {} }, { binding: 2, visibility: STAGE.FRAGMENT, texture: {} });
    entries.push({ binding: 1, resource: device.createSampler({ magFilter: "linear", minFilter: "linear" }) }, { binding: 2, resource: tex.createView() });
  }
  if (points) vbuf = device.createBuffer({ size: Math.max(16, count * 16), usage: BUF.VERTEX | BUF.COPY_DST });
  const bgl = device.createBindGroupLayout({ entries: layoutEntries });
  const group = device.createBindGroup({ layout: bgl, entries });
  const vertex = { module, entryPoint: "vs_main" };
  if (points) vertex.buffers = [{ arrayStride: 16, stepMode: "instance", attributes: [{ shaderLocation: 0, offset: 0, format: "float32x4" }] }];
  const pipe = await (device.createRenderPipelineAsync ?? device.createRenderPipeline).call(device, {
    layout: device.createPipelineLayout({ bindGroupLayouts: [bgl] }), vertex,
    fragment: { module, entryPoint: "fs_main", targets: [points ? { format, blend: { color: ADD, alpha: ADD } } : { format }] },
    primitive: { topology: "triangle-list" },
  });
  const trails = points ? createGpuTrails(device, format) : null;
  const att = { view: null, loadOp: "clear", storeOp: "store", clearValue: parseColor(props.bg) };
  const passDesc = { colorAttachments: [att] }, texDst = { texture: tex }, texLayout = { bytesPerRow: tw * 4, rowsPerImage: th }, texSize = [tw, th];
  const cmds = [null];

  return {
    backend: "webgpu", device,
    frame(w, h) {
      const q = device.queue;
      q.writeBuffer(ubuf, 0, uni.buffer, uni.byteOffset, uni.byteLength);
      if (hasTex) { const data = sim.tex; if (data) q.writeTexture(texDst, data, texLayout, texSize); }
      const verts = points ? sim.verts : null;
      if (verts) q.writeBuffer(vbuf, 0, verts.buffer, verts.byteOffset, verts.byteLength);
      const enc = device.createCommandEncoder();
      const canvasView = context.getCurrentTexture().createView();
      let pass;
      if (trails) pass = trails.begin(enc, Number(sim.props.fade), w, h);
      else { att.view = canvasView; pass = enc.beginRenderPass(passDesc); }
      pass.setPipeline(pipe);
      pass.setBindGroup(0, group);
      if (points) { pass.setVertexBuffer(0, vbuf); pass.draw(6, count); } else pass.draw(3);
      pass.end();
      trails?.end(enc, canvasView);
      cmds[0] = enc.finish();
      q.submit(cmds);
      cmds[0] = null;
    },
    dispose() {
      trails?.dispose();
      ubuf.destroy?.(); vbuf?.destroy?.(); tex?.destroy?.();
      context.unconfigure?.();
      device.destroy?.();
    },
  };
}

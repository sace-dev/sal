// Mocks for the sal-gpu island tests: fake DOM canvas, WebGPU device, WebGL context, sim WASM, env.
import { FakeDoc, FakeEl } from "./dom_shim.mjs";

export const PARAMS_PTR = 4096, TEX_PTR = 8192, VERTS_PTR = 16384;

/** FakeDoc whose `<canvas>` elements expose `getContext(type)` through `contexts[type]()`. */
export class GpuDoc extends FakeDoc {
  constructor(contexts = {}) { super(); this.contexts = contexts; this.canvases = []; this.byId = new Map(); }
  createElement(tag) {
    const el = new FakeEl(this, tag);
    const cls = new Set();
    el.classList = { add: (c) => cls.add(c), remove: (c) => cls.delete(c), contains: (c) => cls.has(c) };
    el.remove = () => el.parentNode?.removeChild(el);
    el.getBoundingClientRect = () => ({ left: 0, top: 0, width: 200, height: 100 });
    el.dispatchEvent = (ev) => { (this.events ??= []).push(ev); return true; };
    el.clientWidth = 200; el.clientHeight = 100;
    if (tag === "canvas") {
      this.canvases.push(el);
      el.getContext = (type) => this.contexts[type]?.(el) ?? null;
    }
    return el;
  }
  querySelector(sel) { const m = /data-sal-id="([^"]+)"/.exec(sel); return m ? this.byId.get(m[1]) ?? null : null; }
}

export function mockSim({ i64 = false } = {}) {
  const memory = { buffer: new ArrayBuffer(65536) };
  const f = new Float32Array(memory.buffer, PARAMS_PTR, 64);
  for (let i = 0; i < 64; i += 1) f[i] = i + 0.5;
  const calls = [];
  const fn = (name) => (...args) => {
    if (i64 && args.some((a) => typeof a !== "bigint")) throw new TypeError("Cannot convert 1 to a BigInt");
    calls.push([name, ...args]);
  };
  const exports = { memory, simInit: fn("init"), simStep: fn("step"), simPointer: fn("pointer"), simAction: fn("action"), simParams: () => PARAMS_PTR };
  return { exports, calls, memory, named: (n) => calls.filter((c) => c[0] === n) };
}

export function mockWebGpu({ adapter = true, compileError = false } = {}) {
  const log = [], writes = [], textures = [], buffers = [], passes = [];
  let destroyed = 0;
  const pass = () => {
    const p = { ops: [], setPipeline: (x) => p.ops.push(["pipe", x]), setBindGroup: () => p.ops.push(["group"]), setVertexBuffer: () => p.ops.push(["vbuf"]),
      setBlendConstant: () => p.ops.push(["blend"]), draw: (...a) => p.ops.push(["draw", ...a]), end: () => p.ops.push(["end"]) };
    passes.push(p);
    return p;
  };
  const device = {
    queue: {
      writeBuffer: (buf, off, data, dataOff = 0, size) => writes.push({ buf, off, data, dataOff, size }),
      writeTexture: (dst, data, layout, size) => textures.push({ dst, data, layout, size }),
      submit: (cmds) => log.push(["submit", cmds.length]),
    },
    createShaderModule: ({ code }) => ({ code, getCompilationInfo: async () => ({ messages: compileError && code.includes("fs_main") ? [{ type: "error", message: "bad wgsl" }] : [] }) }),
    createBuffer: (d) => { const b = { ...d, destroyed: false, destroy() { b.destroyed = true; } }; buffers.push(b); return b; },
    createTexture: (d) => { const t = { ...d, destroyed: false, destroy() { t.destroyed = true; }, createView: () => ({ tex: t }) }; log.push(["texture", d.format]); return t; },
    createSampler: (d) => ({ sampler: d }),
    createBindGroupLayout: (d) => ({ layout: d }),
    createBindGroup: (d) => ({ group: d }),
    createPipelineLayout: (d) => d,
    createRenderPipeline: (d) => { log.push(["pipeline", d.fragment.entryPoint]); return { desc: d, getBindGroupLayout: () => ({}) }; },
    createCommandEncoder: () => ({ beginRenderPass: (d) => { log.push(["pass", d.colorAttachments[0].loadOp]); return pass(); }, finish: () => ({ cmd: true }) }),
    destroy: () => { destroyed += 1; },
  };
  const context = { configured: null, configure(c) { context.configured = c; }, unconfigure() { context.configured = null; }, getCurrentTexture: () => ({ createView: () => ({ canvas: true }) }) };
  const gpu = {
    getPreferredCanvasFormat: () => "bgra8unorm",
    requestAdapter: async () => (adapter ? { requestDevice: async () => device } : null),
  };
  return { gpu, device, context, log, writes, textures, buffers, passes, get destroyed() { return destroyed; } };
}

export function mockGl(kind = "webgl2") {
  const calls = [];
  const C = { VERTEX_SHADER: 1, FRAGMENT_SHADER: 2, COMPILE_STATUS: 3, LINK_STATUS: 4, ARRAY_BUFFER: 5, STATIC_DRAW: 6, DYNAMIC_DRAW: 7,
    TEXTURE_2D: 8, TEXTURE0: 9, RGBA: 10, UNSIGNED_BYTE: 11, LINEAR: 12, CLAMP_TO_EDGE: 13, TEXTURE_MIN_FILTER: 14, TEXTURE_MAG_FILTER: 15,
    TEXTURE_WRAP_S: 16, TEXTURE_WRAP_T: 17, FLOAT: 18, TRIANGLES: 19, POINTS: 20, BLEND: 21, ONE: 22, ZERO: 23, CONSTANT_ALPHA: 24 };
  const gl = new Proxy({ kind, calls, sources: [], lost: 0 }, {
    get(t, k) {
      if (k in t) return t[k];
      if (k in C) return C[k];
      if (k === "getExtension") return () => ({ loseContext: () => { t.lost += 1; } });
      return (...a) => {
        calls.push([k, ...a]);
        if (k === "shaderSource") t.sources.push(a[1]);
        if (k === "getShaderParameter" || k === "getProgramParameter") return true;
        if (k === "getAttribLocation") return 0;
        if (k.startsWith("create")) return { id: calls.length, kind: k };
        if (k === "getUniformLocation") return { name: a[1] };
        return undefined;
      };
    },
  });
  return { gl, calls, named: (n) => calls.filter((c) => c[0] === n) };
}

/** Manual clock + rAF queue + fetch map for `ctx.env`. */
export function mockEnv(extra = {}, files = {}) {
  const frames = [], fetched = [], errors = [];
  let t = 0, id = 0;
  const env = {
    now: () => t, devicePixelRatio: 1, innerWidth: 200, innerHeight: 100, CustomEvent: class { constructor(type, init) { this.type = type; this.detail = init?.detail; } },
    requestAnimationFrame: (f) => { id += 1; frames.push([id, f]); return id; },
    cancelAnimationFrame: (x) => { const i = frames.findIndex(([fid]) => fid === x); if (i >= 0) frames.splice(i, 1); },
    fetch: async (url) => { fetched.push(url); const name = url.split("/").pop(); return name in files ? { ok: true, status: 200, text: async () => files[name] } : { ok: false, status: 404 }; },
    setTimeout: (f, ms) => setTimeout(f, ms), clearTimeout: (x) => clearTimeout(x), onError: (e) => errors.push(e),
    ...extra,
  };
  const step = (ms = 16) => { t += ms; const q = frames.splice(0); for (const [, f] of q) f(t); };
  return { env, frames, fetched, errors, step };
}

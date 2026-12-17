// sal-gpu boot helpers: host environment, sim WASM loading, canvas stage and backend selection
// (WebGPU first, automatic WebGL2 / WebGL1 fallback). Zero deps, ES2022.
import { createWebGpu, openWebGpu } from "./gpu_wgsl.mjs";
import { createWebGl } from "./gpu_webgl.mjs";

/** Browser globals the island uses; tests (or hosts) override any of them via `ctx.env`. */
export function defaultEnv() {
  const g = globalThis, perf = g.performance;
  const now = () => (perf ? perf.now() : Date.now());
  return {
    navigator: g.navigator, fetch: g.fetch?.bind(g), now,
    requestAnimationFrame: g.requestAnimationFrame?.bind(g) ?? ((f) => g.setTimeout(() => f(now()), 16)),
    cancelAnimationFrame: g.cancelAnimationFrame?.bind(g) ?? ((id) => g.clearTimeout(id)),
    devicePixelRatio: g.devicePixelRatio ?? 1, innerWidth: g.innerWidth ?? 300, innerHeight: g.innerHeight ?? 150,
    setTimeout: g.setTimeout?.bind(g), clearTimeout: g.clearTimeout?.bind(g), CustomEvent: g.CustomEvent, onError: null,
  };
}

const withMemory = (ex, inst) => {
  if (ex?.memory) return ex;
  const memory = inst?.memory ?? inst?.exports?.memory;
  return memory ? { ...ex, memory } : ex;
};

/** Sim exports: `ctx.exports` (chunk-backed island), the `sim` chunk via the loader, else `ctx.sal`. */
export async function loadSim(ctx, props) {
  if (ctx.exports?.memory) return ctx.exports;
  const loader = ctx.loader ?? ctx.chunkLoader;
  if (props.sim !== "" && loader) {
    const named = await loader.lookupChunk?.(props.sim);
    const res = await loader.loadWasmChunk(named ? props.sim : `./${props.sim}.wasm`);
    return withMemory(res.exports, res.instance);
  }
  const sal = withMemory(ctx.sal?.exports ?? ctx.sal, ctx.sal?.instance ?? ctx.sal);
  if (sal?.memory) return sal;
  throw new Error("sal-gpu: no sim WASM (set `sim` and provide a chunk loader, or pass exports)");
}

/** Owns the `<canvas class="sal-gpu-canvas">` inside the island element and its pixel size. */
export function createStage(el, doc, env, st) {
  const stage = {
    canvas: null,
    fresh() { // a context type is locked per canvas: every (re)open gets a new one
      const c = doc.createElement("canvas");
      c.className = "sal-gpu-canvas";
      if (stage.canvas && stage.canvas.parentNode === el) el.replaceChild(c, stage.canvas); else el.appendChild(c);
      stage.canvas = c;
      return c;
    },
    size() {
      const c = stage.canvas;
      st.dpr = Math.min(2, Number(env.devicePixelRatio) || 1);
      const w = Math.max(1, Math.round((el.clientWidth || env.innerWidth) * st.dpr));
      const h = Math.max(1, Math.round((el.clientHeight || env.innerHeight) * st.dpr));
      if (c.width !== w) c.width = w;
      if (c.height !== h) c.height = h;
      st.aspect = w / h; st.w = w; st.h = h;
    },
    remove() { stage.canvas?.remove?.(); stage.canvas = null; },
  };
  return stage;
}

/** Open a renderer on a fresh canvas: WebGPU + `.wgsl` when it works end to end, else WebGL + `.glsl`. */
export async function openRenderer(stage, env, base, sim, uni) {
  const shader = sim.props.shader;
  const fetchText = async (ext) => {
    const resp = await env.fetch(`${base}${shader}.${ext}`);
    if (!resp?.ok) throw new Error(`sal-gpu: shader fetch failed (${resp?.status ?? 0}): ${shader}.${ext}`);
    return resp.text();
  };
  stage.fresh(); stage.size();
  let handle = null;
  try { handle = await openWebGpu(env.navigator?.gpu, stage.canvas); } catch (err) { env.onError?.(err); }
  if (handle) {
    try { return await createWebGpu(handle, await fetchText("wgsl"), sim, uni); } catch (err) {
      env.onError?.(err);
      handle.device.destroy?.();
      stage.fresh(); stage.size();
    }
  }
  const gl = createWebGl(stage.canvas, await fetchText("glsl"), sim, uni);
  if (!gl) throw new Error("sal-gpu: neither WebGPU nor WebGL is available");
  return gl;
}

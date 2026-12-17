// `sal-gpu` built-in island: full-bleed GPU canvas driven by a SAL WASM sim. Zero deps, ES2022.
// WebGPU first (`./shaders/<shader>.wgsl`), automatic WebGL2 / WebGL1 fallback (`.glsl`). Config
// JSON comes from the island node's `chunk` (sal-ui `island(tree, "sal-gpu", configJson, style)`),
// `value` or `data-sal-props`; see `gpu_sim.mjs` (`GPU_DEFAULTS`) for the keys. Sim exports:
// `simInit(w, h)`, `simStep(dt)`, `simPointer(kind, nx, ny, dx, dy)` (kind 0 down / 1 move / 2 up),
// `simAction(code, a, b)` (ACT: 1 tap, 2 double-tap, 3 long-press, 4 pinch, 5 wheel, 6 preset/flags
// change (preset, flags), 16 + action on `actionSeq` change (actionSeq, preset)), optional `renderFn(w, h)`.
import { ACT, UNIFORM_FLOATS, bindSim, createTelemetry, packUniforms, readGpuProps } from "./gpu_sim.mjs";
import { createGpuInput } from "./gpu_input.mjs";
import { createStage, defaultEnv, loadSim, openRenderer } from "./gpu_boot.mjs";

export { ACT, GPU_DEFAULTS, readGpuProps } from "./gpu_sim.mjs";
const STRUCTURAL = ["shader", "sim", "mode", "vertsCount", "texW", "texH"];

/**
 * Mount `sal-gpu` into `el`. `ctx`: `{ chunk | value, exports | loader | sal, env, shaderBase }`.
 * Returns `{ update(node), unmount(), backend, sim, canvas, uniforms, tick }`; `update` applies new
 * props in place (same canvas, context and sim) and rebuilds only the pipeline on structural changes.
 */
export async function mountSalGpu(el, ctx = {}) {
  const env = { ...defaultEnv(), ...(ctx.env ?? {}) };
  const doc = el.ownerDocument ?? ctx.doc ?? globalThis.document;
  const base = ctx.shaderBase ?? "./shaders/";
  let props = readGpuProps(ctx, el), sim = null, renderer = null, raf = 0, stopped = false, disposed = false;
  const uni = new Float32Array(UNIFORM_FLOATS);
  const st = { time: 0, aspect: 1, mx: 0.5, my: 0.5, down: 0, preset: Number(props.preset), flags: Number(props.flags), dpr: 1, w: 1, h: 1 };
  const stage = createStage(el, doc, env, st);
  const sp = () => (sim ? sim.ptrOf(sim.props.statePtr) : 0);
  const call = (fn, ...args) => { try { const p = sp(); fn?.(...(p ? [p, ...args] : args)); } catch (err) { env.onError?.(err); } };
  const input = createGpuInput(el, {
    pointer: (k, x, y, dx, dy) => call(sim?.fns.pointerFn, k, x, y, dx, dy),
    action: (code, a, b) => call(sim?.fns.actionFn, code, a, b),
  }, env);
  const tele = createTelemetry(el, env);
  const info = { backend: "", w: 0, h: 0, count: 0 };
  async function start() {
    sim = bindSim(await loadSim(ctx, props), props);
    renderer = await openRenderer(stage, env, base, sim, uni);
    call(sim.fns.initFn, stage.canvas.width, stage.canvas.height);
  }
  const t0 = env.now();
  let last = t0;
  function tick() {
    if (stopped) return;
    raf = env.requestAnimationFrame(tick);
    if (!renderer) return; // rebuilding after a structural update
    try {
      const t = env.now(), dt = Math.min(0.1, Math.max(0, (t - last) / 1000)), c = stage.canvas;
      last = t;
      stage.size();
      call(sim.fns.stepFn, dt);
      const outPtr = sim.ptrOf(sim.props.texPtr) || sim.ptrOf(sim.props.vertsPtr);
      if (sim.fns.renderFn) { if (outPtr) call(sim.fns.renderFn, outPtr, c.width, c.height); else call(sim.fns.renderFn, c.width, c.height); }
      st.time = (t - t0) / 1000; st.mx = input.state.mx; st.my = input.state.my; st.down = input.state.down;
      packUniforms(uni, st, sim.params);
      renderer.frame(c.width, c.height);
      info.backend = renderer.backend; info.w = c.width; info.h = c.height; info.count = Number(sim.props.vertsCount) | 0;
      tele(t, info);
    } catch (err) { stopped = true; env.cancelAnimationFrame(raf); env.onError?.(err); }
  }
  el.classList?.add("sal-gpu-stage");
  try { await start(); } catch (err) {
    input.dispose(); renderer?.dispose(); stage.remove(); el.classList?.remove("sal-gpu-stage");
    throw err;
  }
  raf = env.requestAnimationFrame(tick);

  return {
    get backend() { return renderer?.backend ?? ""; }, get sim() { return sim; }, get canvas() { return stage.canvas; },
    get props() { return props; }, uniforms: uni, input, tick,
    async update(node) {
      if (disposed) return;
      let next;
      try { next = readGpuProps(node, el); } catch (err) { env.onError?.(err); return; }
      const prev = props;
      props = next;
      st.preset = Number(next.preset); st.flags = Number(next.flags);
      if (STRUCTURAL.some((k) => String(prev[k]) !== String(next[k]))) { // new pipeline, same island element
        renderer?.dispose(); renderer = null;
        try {
          if (prev.sim !== next.sim) await start();
          else { sim.setProps(next); renderer = await openRenderer(stage, env, base, sim, uni); }
        } catch (err) { env.onError?.(err); }
        if (disposed) { renderer?.dispose(); renderer = null; }
        return;
      }
      sim.setProps(next);
      if (prev.preset !== next.preset || prev.flags !== next.flags || prev.palette !== next.palette) {
        call(sim.fns.actionFn, ACT.PRESET, st.preset, st.flags);
      }
      if (String(prev.actionSeq) !== String(next.actionSeq)) {
        call(sim.fns.actionFn, ACT.HUD + (Number(next.action) | 0), Number(next.actionSeq), st.preset);
      }
    },
    unmount() {
      if (disposed) return;
      disposed = stopped = true;
      env.cancelAnimationFrame(raf);
      input.dispose();
      renderer?.dispose(); renderer = null;
      stage.remove();
      el.classList?.remove("sal-gpu-stage");
    },
  };
}

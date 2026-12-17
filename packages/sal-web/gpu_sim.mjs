// sal-gpu island: config props, SAL WASM sim binding, shared uniform block and telemetry.
// Zero deps, ES2022. Per-frame paths reuse preallocated typed arrays (no allocations).

export const GPU_DEFAULTS = Object.freeze({
  shader: "", sim: "", mode: "fragment", statePtr: 0, paramsPtr: 0, paramsFloats: 64, texPtr: 0, texW: 0, texH: 0,
  vertsPtr: 0, vertsCount: 0, palette: 0, preset: 0, flags: 0, action: 0, actionSeq: 0, fade: 0.9,
  stepFn: "simStep", initFn: "simInit", pointerFn: "simPointer", actionFn: "simAction", renderFn: "", bg: "#020307",
});
/** Gesture / HUD codes passed as the first `actionFn(code, a, b)` argument. */
export const ACT = Object.freeze({ TAP: 1, DOUBLE_TAP: 2, LONG_PRESS: 3, PINCH: 4, WHEEL: 5, PRESET: 6, HUD: 16 });
export const UNIFORM_FLOATS = 76; // u_meta(4) + u_ctrl(4) + u_params[16](64) + u_view(4)
const NAME_RE = /^[A-Za-z0-9_-]{1,64}$/;

const parseJson = (s) => {
  if (typeof s !== "string" || !s.trim().startsWith("{")) return null;
  try { const v = JSON.parse(s); return v && typeof v === "object" && !Array.isArray(v) ? v : null; } catch { return null; }
};

/** Props from an island node / ctx: `chunk` JSON (sal-ui), else `value` JSON, else `data-sal-props`. */
export function readGpuProps(src, el) {
  const raw = parseJson(src?.chunk) ?? parseJson(src?.value) ?? parseJson(el?.getAttribute?.("data-sal-props")) ?? {};
  const out = { ...GPU_DEFAULTS };
  for (const key of Object.keys(GPU_DEFAULTS)) {
    const v = raw[key], d = GPU_DEFAULTS[key];
    if (typeof d === "number" && (typeof v === "number" || (typeof v === "string" && v !== ""))) out[key] = v;
    else if (typeof d === "string" && typeof v === "string") out[key] = v;
  }
  if (out.shader !== "" && !NAME_RE.test(out.shader)) throw new Error(`sal-gpu: invalid shader name ${out.shader}`);
  if (out.sim !== "" && !NAME_RE.test(out.sim)) throw new Error(`sal-gpu: invalid sim name ${out.sim}`);
  out.mode = out.mode === "points" ? "points" : "fragment";
  return out;
}

/** Wrap a WASM export: plain numbers first, BigInt args once an i64 signature rejects them. */
export function wasmFn(exports, name) {
  const fn = name ? exports?.[name] : null;
  if (typeof fn !== "function") return null;
  let big = false;
  const run = (a, b, c, d, e) => (big
    ? fn(BigInt(Math.trunc(a ?? 0)), BigInt(Math.trunc(b ?? 0)), BigInt(Math.trunc(c ?? 0)), BigInt(Math.trunc(d ?? 0)), BigInt(Math.trunc(e ?? 0)))
    : fn(a, b, c, d, e));
  return (a, b, c, d, e) => {
    try { return run(a, b, c, d, e); } catch (err) {
      if (big || !(err instanceof TypeError) || !/BigInt/i.test(String(err.message))) throw err;
      big = true;
      return run(a, b, c, d, e);
    }
  };
}

/** Bind a sim's exports to the props: pointer resolution (number or export name) + memory views. */
export function bindSim(exports, props) {
  const memory = exports?.memory ?? exports?.sal_memory;
  if (!memory || !memory.buffer) throw new Error("sal-gpu: sim exports no memory");
  const ptr = (v) => (typeof v === "string" && Number.isNaN(Number(v)) ? Number(wasmFn(exports, v)?.() ?? 0) : Number(v)) >>> 0;
  const fns = {};
  for (const k of ["stepFn", "initFn", "pointerFn", "actionFn", "renderFn"]) fns[k] = wasmFn(exports, props[k]);
  let buf = null, params = null, verts = null, tex = null;
  const sim = {
    memory, fns, props,
    /** Typed views over WASM memory, recreated only when memory grows (or props change). */
    views() {
      if (buf === memory.buffer && params) return sim;
      buf = memory.buffer;
      const p = sim.props;
      params = new Float32Array(buf, ptr(p.paramsPtr), Math.min(64, Math.max(0, Number(p.paramsFloats) | 0)));
      const vc = Number(p.vertsCount) | 0, tw = Number(p.texW) | 0, th = Number(p.texH) | 0;
      verts = vc > 0 ? new Float32Array(buf, ptr(p.vertsPtr), vc * 4) : null;
      tex = tw > 0 && th > 0 ? new Uint8Array(buf, ptr(p.texPtr), tw * th * 4) : null;
      return sim;
    },
    get params() { return sim.views(), params; },
    get verts() { return sim.views(), verts; },
    get tex() { return sim.views(), tex; },
    setProps(next) { sim.props = next; buf = null; },
  };
  return sim;
}

/** Fill the shared uniform block in place: u_meta, u_ctrl, u_params[16], u_view (w, h, 1/w, 1/h). */
export function packUniforms(out, s, params) {
  out[0] = s.time; out[1] = s.aspect; out[2] = s.mx; out[3] = s.my;
  out[4] = s.down; out[5] = s.preset; out[6] = s.flags; out[7] = s.dpr;
  if (params) out.set(params, 8);
  out[72] = s.w; out[73] = s.h; out[74] = 1 / Math.max(1, s.w); out[75] = 1 / Math.max(1, s.h);
  return out;
}

/** Throttled (500 ms) telemetry: `data-sal-gpu-stats`, `[data-sal-id="gpu-tele"]` text, `sal-gpu-stats` event. */
export function createTelemetry(el, env, every = 500) {
  let last = -Infinity, frames = 0;
  return (now, info) => {
    frames += 1;
    if (now - last < every) return null;
    const fps = last === -Infinity ? 0 : Math.round((frames * 1000) / (now - last));
    last = now; frames = 0;
    const text = `${info.backend} ${fps}fps ${info.w}x${info.h}${info.count ? ` n=${info.count}` : ""}`;
    el.setAttribute?.("data-sal-gpu-stats", text);
    const node = el.ownerDocument?.querySelector?.('[data-sal-id="gpu-tele"]');
    if (node && node.textContent !== text) node.textContent = text;
    const Ev = env.CustomEvent ?? globalThis.CustomEvent;
    if (typeof Ev === "function") el.dispatchEvent?.(new Ev("sal-gpu-stats", { detail: { ...info, fps }, bubbles: true }));
    return text;
  };
}

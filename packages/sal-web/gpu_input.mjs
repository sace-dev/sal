// sal-gpu tactile input: pointer / multi-touch / pinch / wheel / tap / double-tap / long-press.
// Zero deps, ES2022. `sink.pointer(kind, nx, ny, dx, dy)` (kind 0 down, 1 move, 2 up) and
// `sink.action(code, a, b)` (ACT codes) are called synchronously; `state` is mutated in place.
import { ACT } from "./gpu_sim.mjs";

export const POINTER = Object.freeze({ DOWN: 0, MOVE: 1, UP: 2 });
const EVENTS = ["pointerdown", "pointermove", "pointerup", "pointercancel", "pointerleave", "wheel", "contextmenu"];

/**
 * `createGpuInput(target, sink, opts)` -> `{ state, pointers, dispose() }`. `state` holds
 * `{ mx, my, down, count }` with `mx`/`my` normalized to [0, 1] (y down). `opts`: `setTimeout`,
 * `clearTimeout`, `now`, `doubleTapMs` (300), `longPressMs` (500), `tapSlop` (0.02).
 */
export function createGpuInput(target, sink, opts = {}) {
  const setT = opts.setTimeout ?? globalThis.setTimeout, clearT = opts.clearTimeout ?? globalThis.clearTimeout;
  const now = opts.now ?? (() => globalThis.performance?.now?.() ?? Date.now());
  const doubleTapMs = opts.doubleTapMs ?? 300, longPressMs = opts.longPressMs ?? 500, slop = opts.tapSlop ?? 0.02;
  const state = { mx: 0.5, my: 0.5, down: 0, count: 0 };
  const pointers = new Map(); // pointerId -> { x, y, sx, sy, t, moved }
  let pinchDist = 0, lastTap = -Infinity, longTimer = null, longFired = false, disposed = false;

  const norm = (e, p) => {
    const r = target.getBoundingClientRect?.() ?? { left: 0, top: 0, width: 1, height: 1 };
    p.x = Math.min(1, Math.max(0, (e.clientX - r.left) / (r.width || 1)));
    p.y = Math.min(1, Math.max(0, (e.clientY - r.top) / (r.height || 1)));
  };
  const spread = () => {
    if (pointers.size < 2) return 0;
    const it = pointers.values(), a = it.next().value, b = it.next().value;
    return Math.hypot(a.x - b.x, a.y - b.y);
  };
  const cancelLong = () => { if (longTimer !== null) { clearT?.(longTimer); longTimer = null; } };
  const sync = (p) => { state.mx = p.x; state.my = p.y; state.count = pointers.size; state.down = pointers.size > 0 ? 1 : 0; };

  function onDown(e) {
    const p = { x: 0, y: 0, sx: 0, sy: 0, t: now(), moved: false };
    norm(e, p);
    p.sx = p.x; p.sy = p.y;
    pointers.set(e.pointerId ?? 0, p);
    target.setPointerCapture?.(e.pointerId);
    sync(p);
    pinchDist = spread();
    cancelLong();
    longFired = false;
    if (pointers.size === 1 && typeof setT === "function") {
      longTimer = setT(() => { longTimer = null; if (!disposed && !p.moved) { longFired = true; sink.action?.(ACT.LONG_PRESS, p.x, p.y); } }, longPressMs);
    }
    sink.pointer?.(POINTER.DOWN, p.x, p.y, 0, 0);
  }
  function onMove(e) {
    const p = pointers.get(e.pointerId ?? 0);
    if (!p) { // hover: track position only
      const r = target.getBoundingClientRect?.() ?? { left: 0, top: 0, width: 1, height: 1 };
      state.mx = Math.min(1, Math.max(0, (e.clientX - r.left) / (r.width || 1)));
      state.my = Math.min(1, Math.max(0, (e.clientY - r.top) / (r.height || 1)));
      return;
    }
    const ox = p.x, oy = p.y;
    norm(e, p);
    if (Math.hypot(p.x - p.sx, p.y - p.sy) > slop) { p.moved = true; cancelLong(); }
    sync(p);
    if (pointers.size >= 2) {
      const d = spread();
      if (pinchDist > 0 && d > 0) sink.action?.(ACT.PINCH, d / pinchDist, d - pinchDist);
      pinchDist = d;
    }
    sink.pointer?.(POINTER.MOVE, p.x, p.y, p.x - ox, p.y - oy);
  }
  function onUp(e) {
    const id = e.pointerId ?? 0, p = pointers.get(id);
    if (!p) return;
    pointers.delete(id);
    cancelLong();
    state.count = pointers.size; state.down = pointers.size > 0 ? 1 : 0;
    pinchDist = spread();
    sink.pointer?.(POINTER.UP, p.x, p.y, 0, 0);
    if (e.type !== "pointerup" || p.moved || longFired || pointers.size > 0) return;
    const t = now();
    if (t - lastTap <= doubleTapMs) { lastTap = -Infinity; sink.action?.(ACT.DOUBLE_TAP, p.x, p.y); }
    else { lastTap = t; sink.action?.(ACT.TAP, p.x, p.y); }
  }
  function onWheel(e) {
    e.preventDefault?.();
    sink.action?.(ACT.WHEEL, Math.sign(e.deltaY || 0), e.deltaY || 0);
  }
  const handlers = {
    pointerdown: onDown, pointermove: onMove, pointerup: onUp, pointercancel: onUp, pointerleave: onUp,
    wheel: onWheel, contextmenu: (e) => e.preventDefault?.(),
  };
  for (const type of EVENTS) target.addEventListener(type, handlers[type], type === "wheel" ? { passive: false } : undefined);

  return {
    state, pointers,
    dispose() {
      if (disposed) return;
      disposed = true;
      cancelLong();
      for (const type of EVENTS) target.removeEventListener(type, handlers[type], type === "wheel" ? { passive: false } : undefined);
      pointers.clear();
    },
  };
}

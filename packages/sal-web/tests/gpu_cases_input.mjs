// sal-gpu input (pointer / multi-touch / pinch / taps / long-press / wheel) + apollo_gpu.css cases.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { ACT } from "../gpu_sim.mjs";
import { POINTER, createGpuInput } from "../gpu_input.mjs";
import { fire } from "./dom_shim.mjs";
import { GpuDoc } from "./gpu_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function rig() {
  const doc = new GpuDoc();
  const el = doc.body.appendChild(doc.createElement("div"));
  const log = [], timers = new Map();
  let t = 0, tid = 0;
  const sink = { pointer: (...a) => log.push(["p", ...a]), action: (...a) => log.push(["a", ...a]) };
  const input = createGpuInput(el, sink, {
    now: () => t, setTimeout: (f) => { tid += 1; timers.set(tid, f); return tid; }, clearTimeout: (id) => timers.delete(id),
  });
  const ev = (type, id, x, y, extra = {}) => fire(el, type, { pointerId: id, clientX: x, clientY: y, ...extra });
  return { el, log, timers, input, ev, advance: (ms) => { t += ms; }, acts: () => log.filter((l) => l[0] === "a").map((l) => l[1]) };
}

test("gpu_input: drag -> normalized down/move/up with deltas, no tap after a drag", () => {
  const { log, input, ev, acts } = rig();
  ev("pointerdown", 1, 100, 50);
  assert.deepEqual(log[0], ["p", POINTER.DOWN, 0.5, 0.5, 0, 0]);
  assert.deepEqual(input.state, { mx: 0.5, my: 0.5, down: 1, count: 1 });
  ev("pointermove", 1, 150, 75);
  assert.deepEqual(log[1], ["p", POINTER.MOVE, 0.75, 0.75, 0.25, 0.25]);
  ev("pointerup", 1, 150, 75);
  assert.deepEqual(log[2], ["p", POINTER.UP, 0.75, 0.75, 0, 0]);
  assert.equal(input.state.down, 0);
  assert.deepEqual(acts(), []);
  ev("pointermove", 9, 400, -10); // hover clamps to [0, 1]
  assert.deepEqual([input.state.mx, input.state.my], [1, 0]);
});

test("gpu_input: tap, double-tap, then a slow second tap is a fresh tap", () => {
  const { ev, acts, advance } = rig();
  ev("pointerdown", 1, 20, 20); ev("pointerup", 1, 20, 20);
  advance(120);
  ev("pointerdown", 1, 21, 20); ev("pointerup", 1, 21, 20);
  advance(1000);
  ev("pointerdown", 1, 20, 20); ev("pointerup", 1, 20, 20);
  assert.deepEqual(acts(), [ACT.TAP, ACT.DOUBLE_TAP, ACT.TAP]);
});

test("gpu_input: long-press fires once and suppresses the tap; a drag cancels it", () => {
  const { ev, acts, timers } = rig();
  ev("pointerdown", 1, 50, 50);
  assert.equal(timers.size, 1);
  [...timers.values()][0]();
  timers.clear();
  ev("pointerup", 1, 50, 50);
  assert.deepEqual(acts(), [ACT.LONG_PRESS]);
  ev("pointerdown", 1, 50, 50);
  ev("pointermove", 1, 90, 50);
  assert.equal(timers.size, 0, "moving cancels the long-press timer");
});

test("gpu_input: multi-touch pinch reports scale ratio + delta; pointers tracked in a Map", () => {
  const { log, input, ev } = rig();
  ev("pointerdown", 1, 80, 50); ev("pointerdown", 2, 120, 50);
  assert.equal(input.pointers.size, 2);
  assert.equal(input.state.count, 2);
  ev("pointermove", 2, 160, 50);
  const pinch = log.find((l) => l[0] === "a" && l[1] === ACT.PINCH);
  assert.ok(Math.abs(pinch[2] - 2) < 1e-9, `ratio ${pinch[2]}`);
  assert.ok(Math.abs(pinch[3] - 0.2) < 1e-9);
  ev("pointercancel", 1, 0, 0); ev("pointerup", 2, 160, 50);
  assert.equal(input.pointers.size, 0);
  assert.ok(!log.some((l) => l[0] === "a" && l[1] === ACT.TAP), "multi-touch never taps");
});

test("gpu_input: wheel zoom prevents default; dispose removes 100% of listeners + timers", () => {
  const { el, ev, acts, input, timers } = rig();
  const before = el.listeners.length;
  assert.ok(before >= 7);
  const w = ev("wheel", 0, 0, 0, { deltaY: -120 });
  assert.ok(w.defaultPrevented);
  assert.deepEqual(acts(), [ACT.WHEEL]);
  ev("pointerdown", 1, 10, 10);
  input.dispose();
  assert.equal(el.listeners.length, 0);
  assert.equal(timers.size, 0);
  assert.equal(input.pointers.size, 0);
  input.dispose();
});

test("apollo_gpu.css: full-bleed safe-area stage, HUD/pill glass, imported by apollo.css", () => {
  const css = readFileSync(new URL("../apollo_gpu.css", import.meta.url), "utf8");
  const body = css.replace(/\/\*[\s\S]*?\*\//g, "");
  let depth = 0;
  for (const ch of body) { depth += ch === "{" ? 1 : ch === "}" ? -1 : 0; assert.ok(depth >= 0 && depth <= 2); }
  assert.equal(depth, 0);
  const stage = /\.sal-gpu-stage \{([^}]*)\}/.exec(body)[1];
  for (const decl of ["position: fixed;", "100lvh", "env(safe-area-inset-top", "touch-action: none;", "user-select: none;"]) assert.ok(stage.includes(decl), decl);
  for (const cls of [".sal-gpu-canvas", ".sal-gpu-hud", ".sal-gpu-pill", "backdrop-filter", '[data-sal-island="sal-gpu"]']) assert.ok(body.includes(cls), cls);
  assert.match(readFileSync(new URL("../apollo.css", import.meta.url), "utf8"), /@import url\("\.\/apollo_gpu\.css"\);/);
});

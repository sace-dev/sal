// mountSalApp: pure-functional `frame.state` threading, 1-arg compatibility, queue backpressure.
import assert from "node:assert/strict";
import { mountSalApp } from "../app.mjs";
import { createEventLoop, MAX_QUEUE_LEN, normalizeEvent } from "../app_loop.mjs";
import { settle, win } from "./cmds_mocks.mjs";
import { fakeTimers } from "./cmds_ux_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

const seams = { dom: { patchTree() {}, attachDelegatedEvents: () => () => {} }, router: { navigate() {} } };
const frame = (state, cmds = []) => JSON.stringify({ v: 1, tree: { k: "col" }, ...(state === undefined ? {} : { state }), cmds });

test("2-arg salAppEvent(state, ev) receives the last frame.state", async () => {
  const seen = [];
  const sal = {
    salAppInit: () => frame("count=0"),
    salAppEvent(state, raw) {
      const ev = JSON.parse(raw);
      seen.push([state, ev.kind, ev.id]);
      const n = Number(state.split("=")[1]) + 1;
      return ev.kind === "noop" ? "" : frame(ev.id === "keep" ? undefined : `count=${n}`);
    },
  };
  const app = await mountSalApp({ ...seams, root: {}, sal, doc: { title: "" }, win: win() });
  app.dispatch({ kind: "click", id: "a" });
  app.dispatch({ kind: "click", id: "b" });
  app.dispatch({ kind: "click", id: "keep" });
  app.dispatch({ kind: "click", id: "c" });
  assert.deepEqual(seen, [["count=0", "click", "a"], ["count=1", "click", "b"], ["count=2", "click", "keep"], ["count=2", "click", "c"]]);
  assert.equal(app.appState, "count=3");
  app.destroy();
});

test("1-arg salAppEvent(ev) apps are unchanged; missing state starts as \"\"", async () => {
  const args = [];
  const sal = { salAppInit: () => frame(), salAppEvent: (...a) => { args.push(a); return ""; } };
  // A rest-arg function has length 0 -> treated as 1-arg.
  const app = await mountSalApp({ ...seams, root: {}, sal, doc: { title: "" }, win: win() });
  app.dispatch({ kind: "key", id: "k", value: "mod+k" });
  assert.equal(args.length, 1);
  assert.equal(args[0].length, 1);
  assert.deepEqual(JSON.parse(args[0][0]), { kind: "key", id: "k", value: "mod+k", checked: false, ok: true, status: 0 });
  const two = [];
  const sal2 = { salAppInit: () => frame(), salAppEvent: (s, ev) => { two.push([s, JSON.parse(ev).kind]); return ""; } };
  const app2 = await mountSalApp({ ...seams, root: {}, sal: sal2, doc: { title: "" }, win: win() });
  app2.dispatch({ kind: "ws", id: "w", status: 2 });
  assert.deepEqual(two, [["", "ws"]]);
  app.destroy();
  app2.destroy();
});

test("new event kinds key/close/ws/sse are accepted", () => {
  for (const kind of ["key", "close", "ws", "sse"]) assert.equal(normalizeEvent({ kind, id: "x" }).kind, kind);
  assert.equal(normalizeEvent({ kind: "wss" }), null);
});

test("backpressure: queue capped at 512, error reported once per burst, then recovers", () => {
  const errors = [], seen = [];
  let flood = 0;
  const sal = {
    salAppInit: () => "",
    salAppEvent: (raw) => { seen.push(JSON.parse(raw).id); return ""; },
  };
  const applyFrame = () => {
    if (flood === 0) return;
    const n = flood;
    flood = 0;
    const accepted = Array.from({ length: n }, (_, i) => loop.dispatch({ kind: "ws", id: `m${i}` })).filter(Boolean).length;
    assert.equal(accepted, MAX_QUEUE_LEN);
  };
  const loop = createEventLoop({ sal, applyFrame, onError: (e) => errors.push(e), setTimeoutImpl: (fn) => fn() });
  loop.init("/");
  flood = 2000;
  assert.equal(loop.dispatch({ kind: "click", id: "go" }), true);
  assert.equal(errors.length, 1, "one report per burst");
  assert.match(errors[0].message, /queue full/);
  assert.equal(seen.length, 1 + MAX_QUEUE_LEN, "only the capped backlog is delivered");
  flood = 600;
  loop.dispatch({ kind: "click", id: "again" });
  assert.equal(errors.length, 2, "a new burst reports again");
});

test("timer + ws events from a mounted app reach salAppEvent; destroy() stops them", async () => {
  const timers = fakeTimers(), seen = [];
  const sal = {
    salAppInit: () => frame("s0", [{ k: "set_timeout", id: "t", ms: 50 }]),
    salAppEvent: (state, raw) => { seen.push([state, JSON.parse(raw).kind]); return ""; },
  };
  const app = await mountSalApp({ ...seams, root: {}, sal, doc: { title: "" }, win: win(), cmdOptions: { ...timers } });
  await settle(3);
  timers.fireAll();
  assert.deepEqual(seen, [["s0", "timer"]]);
  app.dispatch({ kind: "click", id: "x" });
  await settle(1);
  app.destroy();
  assert.equal(timers.live.size, 0);
});

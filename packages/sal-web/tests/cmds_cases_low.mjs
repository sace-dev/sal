// Blind-audit LOW regressions: `?` shortcut + IME, timer Infinity / overflow 429, blocked reconnect.
import assert from "node:assert/strict";
import { createCommandRunner, MAX_CMDS_PER_FRAME, replyKindOf, runFrameCmds } from "../cmds.mjs";
import { fakeDoc, fakeSocketClass, fakeTimers, fakeWin } from "./cmds_ux_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

const key = (k, mods = {}) => {
  const e = { key: k, target: null, prevented: 0, ...mods };
  e.preventDefault = () => { e.prevented += 1; };
  return e;
};

test("shortcut `?` fires with Shift held (US Shift+/); letters still require exact shift", async () => {
  const win = fakeWin(), events = [];
  const r = createCommandRunner({ win, doc: fakeDoc(), dispatch: (ev) => events.push(ev) });
  await r.run({ k: "shortcut_add", id: "help", value: "?" });
  await r.run({ k: "shortcut_add", id: "plus", value: "mod++" });
  await r.run({ k: "shortcut_add", id: "k", value: "k" });
  await r.run({ k: "shortcut_add", id: "bang", value: "shift+!" });
  win.fire("keydown", key("?", { shiftKey: true }));
  win.fire("keydown", key("+", { shiftKey: true, ctrlKey: true }));
  win.fire("keydown", key("K", { shiftKey: true }));
  win.fire("keydown", key("!"));
  win.fire("keydown", key("!", { shiftKey: true }));
  assert.deepEqual(events.map((e) => e.id), ["help", "plus", "bang"]);
});

test("shortcuts ignore keydown while an IME composition is active", async () => {
  const win = fakeWin(), events = [];
  const r = createCommandRunner({ win, doc: fakeDoc(), dispatch: (ev) => events.push(ev) });
  await r.run({ k: "shortcut_add", id: "esc", value: "escape" });
  await r.run({ k: "shortcut_add", id: "save", value: "mod+s" });
  const composing = key("Escape", { isComposing: true });
  win.fire("keydown", composing);
  win.fire("keydown", key("s", { ctrlKey: true, isComposing: true }));
  assert.equal(composing.prevented, 0, "IME Escape is left to the IME");
  win.fire("keydown", key("Escape"));
  assert.deepEqual(events.map((e) => e.id), ["esc"]);
});

test("set_timeout: Infinity clamps to MAX_TIMER_MS; NaN / negative / -Infinity clamp to 0", async () => {
  const timers = fakeTimers();
  const r = createCommandRunner({ win: fakeWin(), doc: fakeDoc(), dispatch: () => {}, ...timers });
  const msOf = async (ms) => {
    await r.run({ k: "set_timeout", id: "t", ms });
    return [...timers.live.values()][0].ms;
  };
  assert.equal(await msOf(Infinity), 3_600_000);
  assert.equal(await msOf(-Infinity), 0);
  assert.equal(await msOf(NaN), 0);
  assert.equal(await msOf(-1), 0);
  assert.equal(await msOf(1_234.9), 1_234);
});

test("set_timeout past the per-frame cap replies `timer` 429", async () => {
  assert.equal(replyKindOf({ k: "set_timeout", id: "t" }), "timer");
  const got = [], ran = [];
  const cmds = Array.from({ length: MAX_CMDS_PER_FRAME }, (_, i) => ({ k: "log", id: `l${i}` }));
  cmds.push({ k: "set_timeout", id: "late", ms: 5 });
  runFrameCmds(cmds, { runner: { run: (c) => { ran.push(c.id); return null; } }, dispatch: (ev) => got.push(ev), isLive: () => true, onError: (e) => { throw e; } });
  await new Promise((res) => setTimeout(res, 0));
  assert.equal(ran.length, MAX_CMDS_PER_FRAME);
  assert.deepEqual(got.map((e) => [e.kind, e.id, e.ok, e.status]), [["timer", "late", false, 429]]);
});

test("a blocked ws/sse reconnect keeps the live socket with the same id", async () => {
  const events = [], WS = fakeSocketClass(), ES = fakeSocketClass();
  const r = createCommandRunner({ win: fakeWin("https://app.example/"), WebSocketImpl: WS, EventSourceImpl: ES, dispatch: (ev) => events.push(ev) });
  await r.run({ k: "ws_connect", id: "live", url: "/ws" });
  await r.run({ k: "sse_connect", id: "feed", url: "/events" });
  WS.instances[0].open();
  const bad = await r.run({ k: "ws_connect", id: "live", url: "wss://evil.example/ws" });
  assert.deepEqual([bad.kind, bad.value, bad.ok], ["ws", "blocked url", false]);
  assert.equal((await r.run({ k: "sse_connect", id: "feed", url: "javascript:1" })).value, "blocked url");
  assert.equal(WS.instances[0].closed, 0, "existing ws untouched");
  assert.equal(ES.instances[0].closed, 0, "existing sse untouched");
  assert.equal(await r.run({ k: "ws_send", id: "live", value: "still here" }), null);
  assert.deepEqual(WS.instances[0].sent, ["still here"]);
  await r.run({ k: "ws_connect", id: "live", url: "/ws2" });
  assert.equal(WS.instances[0].closed, 1, "a valid reconnect still replaces the old socket");
  assert.equal(WS.instances[1].url, "wss://app.example/ws2");
});

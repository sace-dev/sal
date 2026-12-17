// ws_connect / ws_send / ws_close and sse_connect / sse_close command cases (fake sockets).
import assert from "node:assert/strict";
import { createCommandRunner } from "../cmds.mjs";
import { resolveRealtimeUrl } from "../cmds_realtime.mjs";
import { fakeSocketClass, fakeWin } from "./cmds_ux_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function setup(href = "https://app.example/home", extra = {}) {
  const events = [], WS = fakeSocketClass(), ES = fakeSocketClass();
  const r = createCommandRunner({ win: fakeWin(href), WebSocketImpl: WS, EventSourceImpl: ES, dispatch: (ev) => events.push(ev), ...extra });
  return { r, events, WS, ES };
}
const brief = (events) => events.map((e) => [e.kind, e.id, e.value.length > 20 ? e.value.length : e.value, e.ok, e.status]);

test("resolveRealtimeUrl: same-origin relative upgrade, no ws: on https, no creds/foreign origins", () => {
  const p = { baseHref: "https://app.example/home" };
  assert.equal(resolveRealtimeUrl("/ws/live", "ws", p).href, "wss://app.example/ws/live");
  assert.equal(resolveRealtimeUrl("wss://app.example/x", "ws", p).href, "wss://app.example/x");
  assert.equal(resolveRealtimeUrl("/ws", "ws", { baseHref: "http://localhost:8080/" }).href, "ws://localhost:8080/ws");
  for (const bad of ["ws://app.example/x", "wss://evil.example/x", "wss://u:p@app.example/x", "javascript:alert(1)",
    "file:///etc/passwd", "/ws\u0000", "\\\\evil", "", "//evil.example/ws"]) {
    assert.equal(resolveRealtimeUrl(bad, "ws", p), null, bad);
  }
  assert.equal(resolveRealtimeUrl("wss://rt.example/x", "ws", { ...p, allowedOrigins: ["wss://rt.example"] }).href, "wss://rt.example/x");
  assert.equal(resolveRealtimeUrl("wss://rt.example/x", "ws", { ...p, allowedOrigins: ["https://rt.example"] }).href, "wss://rt.example/x");
  assert.equal(resolveRealtimeUrl("wss://any.example/x", "ws", { ...p, allowExternalFetch: true }).href, "wss://any.example/x");
  assert.equal(resolveRealtimeUrl("/events", "sse", p).href, "https://app.example/events");
  assert.equal(resolveRealtimeUrl("http://app.example/events", "sse", p), null, "no mixed content");
  assert.equal(resolveRealtimeUrl("wss://app.example/x", "sse", p), null);
});

test("ws_connect forwards open/message/close; ws_send and ws_close", async () => {
  const { r, events, WS } = setup();
  assert.equal(await r.run({ k: "ws_connect", id: "live", url: "/ws/live" }), null);
  const s = WS.instances[0];
  assert.equal(s.url, "wss://app.example/ws/live");
  assert.equal((await r.run({ k: "ws_send", id: "live", value: "early" })).ok, false, "not open yet");
  s.open();
  s.fire("message", { data: "hello" });
  s.fire("message", { data: new ArrayBuffer(4) });
  assert.equal(await r.run({ k: "ws_send", id: "live", value: "ping" }), null);
  assert.deepEqual(s.sent, ["ping"]);
  const big = await r.run({ k: "ws_send", id: "live", value: "é".repeat(600 * 1024) });
  assert.deepEqual([big.ok, big.status], [false, 0], "1 MiB UTF-8 byte cap (1.2 MB here)");
  s.fire("close", { reason: "bye", wasClean: true });
  assert.deepEqual(brief(events), [["ws", "live", "", true, 1], ["ws", "live", "hello", true, 2], ["ws", "live", "bye", true, 3]]);
  assert.equal((await r.run({ k: "ws_send", id: "live", value: "x" })).value, "not open");
  await r.run({ k: "ws_connect", id: "b", url: "/b" });
  await r.run({ k: "ws_close", id: "b" });
  assert.equal(WS.instances[1].closed, 1);
  WS.instances[1].fire("message", { data: "late" });
  assert.equal(events.length, 3, "closed sockets never dispatch");
});

test("ws_connect rejects blocked URLs, oversized inbound frames close with 413, max 8 connections", async () => {
  const { r, events, WS, ES } = setup();
  assert.deepEqual(brief([await r.run({ k: "ws_connect", id: "x", url: "ws://app.example/x" })]), [["ws", "x", "blocked url", false, 0]]);
  assert.equal((await r.run({ k: "ws_connect", id: "y", url: "wss://evil.example/x" })).ok, false);
  assert.equal(WS.instances.length, 0);
  await r.run({ k: "ws_connect", id: "big", url: "/ws" });
  WS.instances[0].fire("message", { data: "a".repeat(1024 * 1024 + 1) });
  assert.deepEqual(brief(events), [["ws", "big", "message too large", false, 413]]);
  assert.equal(WS.instances[0].closed, 1);
  for (let i = 0; i < 4; i += 1) await r.run({ k: "ws_connect", id: `w${i}`, url: "/ws" });
  for (let i = 0; i < 4; i += 1) await r.run({ k: "sse_connect", id: `e${i}`, url: "/sse" });
  const over = await r.run({ k: "sse_connect", id: "e9", url: "/sse" });
  assert.deepEqual([over.kind, over.ok, over.status, over.value], ["sse", false, 0, "too many connections"]);
  assert.equal(await r.run({ k: "ws_connect", id: "w0", url: "/ws2" }), null, "same id replaces, not counted twice");
  assert.equal(WS.instances[1].closed, 1);
  WS.instances[1].fire("message", { data: "stale" });
  assert.equal(events.length, 1, "a replaced socket is silenced");
  assert.equal(ES.instances.length, 4);
});

test("sse_connect forwards open/message/error; dispose closes everything and ignores late callbacks", async () => {
  const { r, events, WS, ES } = setup();
  await r.run({ k: "sse_connect", id: "feed", url: "/events" });
  const es = ES.instances[0];
  assert.deepEqual([es.url, es.init.withCredentials], ["https://app.example/events", false]);
  es.open();
  es.fire("message", { data: "tick" });
  es.fire("error", {});
  assert.deepEqual(brief(events), [["sse", "feed", "", true, 1], ["sse", "feed", "tick", true, 2], ["sse", "feed", "error", false, 0]]);
  assert.equal((await r.run({ k: "sse_connect", id: "x", url: "https://evil.example/e" })).ok, false);
  await r.run({ k: "ws_connect", id: "w", url: "/ws" });
  await r.run({ k: "sse_close", id: "feed" });
  assert.equal(es.closed, 1);
  await r.run({ k: "sse_connect", id: "feed2", url: "/events" });
  r.dispose();
  assert.equal(WS.instances[0].closed, 1);
  assert.equal(ES.instances[1].closed, 1);
  WS.instances[0].open();
  ES.instances[1].fire("message", { data: "late" });
  assert.equal(events.length, 3);
  assert.equal(await r.run({ k: "ws_connect", id: "after", url: "/ws" }), null);
  assert.equal(WS.instances.length, 1, "a disposed runner opens nothing");
});

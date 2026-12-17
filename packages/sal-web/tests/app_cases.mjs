// mountSalApp end-to-end cases (mock SAL app, DOM, router).
import assert from "node:assert/strict";
import { mountSalApp } from "../app.mjs";
import { mockFetch, mockStorage, settle, win } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function mockApp() {
  const calls = [];
  let depth = 0, maxDepth = 0, count = 0;
  const frame = (text, cmds = []) => JSON.stringify({ v: 1, title: `T${count}`, tree: { k: "col", c: [{ k: "text", text }, { k: "island", id: "i", island: "clock" }] }, cmds });
  const enter = (fn) => { depth += 1; maxDepth = Math.max(maxDepth, depth); try { return fn(); } finally { depth -= 1; } };
  return {
    calls, get maxDepth() { return maxDepth; },
    salAppInit: (path) => enter(() => { calls.push(["init", path]); return frame(`init ${path}`, [{ k: "kv_get", id: "boot", key: "count" }]); }),
    salAppEvent: (raw) => enter(() => {
      const ev = JSON.parse(raw);
      calls.push([ev.kind, ev.id, ev.value]);
      count += 1;
      if (ev.kind === "kv" && ev.id === "boot") return frame("booted", [{ k: "kv_set", id: "save", key: "count", value: "1" }, { k: "navigate", path: "/next" }]);
      if (ev.kind === "click") return frame("clicked", [{ k: "http_fetch", id: "h", method: "GET", url: "/api/x" }]);
      if (ev.kind === "http") return "";
      return frame(`${ev.kind}`);
    }),
  };
}

test("mountSalApp event -> frame -> cmd -> event loop is re-entrancy safe", async () => {
  const sal = mockApp();
  const patches = [], mounted = [], doc = { title: "" };
  let routerOnRoute = null, delegated = null, detached = 0, routerDestroyed = 0;
  const dom = {
    patchTree(root, prev, next, ctx) {
      patches.push(next.c[0].text);
      if (!prev) ctx.onIslandMount({ id: "isl" }, next.c[1]);
      if (next.c[0].text === "clicked") ctx.dispatch({ kind: "input", id: "sync", value: "during-patch" });
    },
    attachDelegatedEvents(root, dispatch) { delegated = dispatch; return () => { detached += 1; }; },
  };
  const createRouter = ({ onRoute }) => {
    routerOnRoute = onRoute;
    return { navigate: (p) => onRoute(p), currentPath: () => "/start", destroy: () => { routerDestroyed += 1; } };
  };
  const storage = mockStorage();
  storage.setItem("sal:count", "41");
  const app = await mountSalApp({
    root: {}, sal, doc, win: win(), dom, createRouter,
    fetchImpl: mockFetch({ "https://app.example/api/x": { status: 200, body: "data" } }),
    islands: { clock: () => { mounted.push("on"); return () => mounted.push("off"); } },
    cmdOptions: { storage },
  });
  assert.deepEqual(sal.calls[0], ["init", "/start"]);
  await settle(8);
  assert.deepEqual(sal.calls.slice(1, 3), [["kv", "boot", "41"], ["route", "", "/next"]]);
  assert.equal(storage.map.get("sal:count"), "1");
  assert.equal(doc.title.startsWith("T"), true);
  assert.equal(typeof routerOnRoute, "function");
  delegated({ kind: "click", id: "btn", value: "" });
  await settle(8);
  const kinds = sal.calls.map((c) => c[0]);
  assert.deepEqual(kinds.slice(kinds.indexOf("click")), ["click", "input", "http"]);
  assert.deepEqual(sal.calls.at(-1), ["http", "h", "data"]);
  assert.equal(sal.maxDepth, 1, "never re-entered WASM synchronously");
  assert.equal(app.dispatch({ kind: "bogus" }), false, "unknown kinds dropped");
  assert.deepEqual(mounted, ["on"]);
  app.destroy();
  assert.deepEqual(mounted, ["on", "off"]);
  assert.equal(detached, 1);
  assert.equal(routerDestroyed, 1);
  assert.equal(app.dispatch({ kind: "click", id: "x" }), false);
});

test("mountSalApp loads SAL via generated .wasm.mjs bridge and rejects bad frames", async () => {
  const imported = [], errors = [];
  const bridge = { instantiateSal: async (bytes) => ({ exports: { salAppInit: () => '{"v":2,"tree":{}}', salAppEvent: () => "not json", len: bytes.length } }) };
  const app = await mountSalApp({
    root: {}, wasmUrl: "/app.wasm", win: win(), doc: { title: "" },
    importImpl: async (h) => { imported.push(h); return bridge; },
    fetchImpl: async () => ({ ok: true, status: 200, arrayBuffer: async () => new ArrayBuffer(4) }),
    dom: { patchTree: () => { throw new Error("must not patch"); }, attachDelegatedEvents: () => () => {} },
    router: { navigate: () => {} },
    onError: (e) => errors.push(e.message),
  });
  assert.deepEqual(imported, ["https://app.example/app.wasm.mjs"], "resolved against the page");
  assert.equal(app.sal.len, 4);
  app.dispatch({ kind: "click", id: "b" });
  assert.equal(errors.length, 2);
  assert.match(errors[0], /v === 1/);
  await assert.rejects(mountSalApp({ root: {}, sal: {}, dom: {}, router: { navigate() {} } }), /salAppInit/);
  app.destroy();
});

test("mountSalApp resolves namespaced <ns>::salAppInit/Event exports and rejects ambiguity", async () => {
  const seen = [];
  const nsSal = Object.assign(Object.create(null), {
    "demo::spa::salAppInit": (p) => { seen.push(p); return JSON.stringify({ v: 1, title: "NS", tree: { k: "box" }, cmds: [] }); },
    "demo::spa::salAppEvent": () => "",
  });
  const app = await mountSalApp({
    root: {}, sal: nsSal, win: win(), doc: { title: "" },
    dom: { patchTree() {}, attachDelegatedEvents: () => () => {} }, router: { navigate() {}, currentPath: () => "/ns" },
  });
  assert.deepEqual(seen, ["/ns"]);
  app.destroy();
  const dup = { "a::salAppInit": () => "", "b::salAppInit": () => "", "a::salAppEvent": () => "" };
  await assert.rejects(mountSalApp({ root: {}, sal: dup, dom: {}, router: { navigate() {} } }), /Ambiguous/);
});

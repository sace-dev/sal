// mountSalApp integration with the REAL dom.mjs patcher + router.mjs over the in-memory DOM shim.
import assert from "node:assert/strict";
import { mountSalApp } from "../app.mjs";
import { FakeNode, fire, mount } from "./dom_shim.mjs";
import { mockStorage, settle } from "./cmds_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function makeWin(doc, href) {
  const win = new FakeNode(doc);
  win.document = doc;
  win.scrollTo = () => {};
  win.setTimeout = setTimeout;
  const setLoc = (h) => {
    const u = new URL(h, win.location?.href ?? href);
    win.location = { href: u.href, origin: u.origin, pathname: u.pathname, search: u.search, hash: u.hash, protocol: u.protocol };
  };
  setLoc(href);
  win.history = { pushState: (_s, _t, u) => setLoc(u), replaceState: (_s, _t, u) => setLoc(u) };
  return win;
}

/** Counter app: click `inc` -> count + kv_set; `route` -> page title; never re-entered. */
function counterApp() {
  const st = { count: 0, path: "", depth: 0, maxDepth: 0, events: [] };
  const view = (cmds = []) => JSON.stringify({
    v: 1, title: `n=${st.count}`, cmds,
    tree: { k: "col", c: [
      { k: "heading", text: `Page ${st.path}` },
      { k: "button", id: "inc", text: `Count ${st.count}` },
      { k: "link", id: "nav", href: "/about", text: "About" },
      ...(st.path === "/about" ? [] : [{ k: "island", id: "isl", island: "ticker" }]),
    ] },
  });
  const enter = (fn) => {
    st.depth += 1; st.maxDepth = Math.max(st.maxDepth, st.depth);
    try { return fn(); } finally { st.depth -= 1; }
  };
  return {
    st,
    salAppInit: (path) => enter(() => { st.path = path; return view(); }),
    salAppEvent: (raw) => enter(() => {
      const ev = JSON.parse(raw);
      st.events.push(`${ev.kind}:${ev.id}:${ev.value}`);
      if (ev.kind === "click" && ev.id === "inc") { st.count += 1; return view([{ k: "kv_set", id: "save", key: "n", value: String(st.count) }]); }
      if (ev.kind === "route") { st.path = ev.value; return view(); }
      return "";
    }),
  };
}

test("mountSalApp + real dom.mjs/router.mjs: click, kv reply, SPA link, island cleanup", async () => {
  const { doc, root } = mount();
  const win = makeWin(doc, "https://app.example/");
  const sal = counterApp();
  const storage = mockStorage();
  const ticks = [];
  const app = await mountSalApp({
    root, sal, win, doc, cmdOptions: { storage },
    islands: { ticker: (el) => { ticks.push("mount"); return () => ticks.push("cleanup"); } },
  });
  const col = root.childNodes[0];
  assert.equal(col.childNodes[0].textContent, "Page /");
  await settle(3);
  assert.deepEqual(ticks, ["mount"]);
  fire(col.childNodes[1], "click");
  assert.equal(col.childNodes[1].textContent, "Count 1");
  assert.equal(doc.title, "n=1");
  await settle(3);
  assert.equal(storage.map.get("sal:n"), "1");
  assert.ok(sal.st.events.includes("kv:save:"), "kv reply fed back into SAL");
  const ev = fire(col.childNodes[2], "click");
  assert.equal(ev.defaultPrevented, true, "internal link intercepted by SPA router");
  await settle(3);
  assert.equal(win.location.pathname, "/about");
  assert.equal(root.childNodes[0].childNodes[0].textContent, "Page /about");
  assert.deepEqual(ticks, ["mount", "cleanup"], "island cleaned up when removed from tree");
  assert.equal(sal.st.maxDepth, 1, "never re-entered WASM");
  app.destroy();
  const before = sal.st.events.length;
  fire(root.childNodes[0].childNodes[1], "click");
  assert.equal(sal.st.events.length, before, "events detached after destroy");
});

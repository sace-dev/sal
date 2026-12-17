// Blind-audit regressions for the DOM patcher, delegated events, URL safety and the SPA router.
import assert from "node:assert/strict";
import { normalizeEvent } from "../app_loop.mjs";
import { attachDelegatedEvents, isSafeUrl, patchTree } from "../dom.mjs";
import { createSpaRouter } from "../router.mjs";
import { FakeNode, fire, mount } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

test("toggle checkbox emits a `toggle` SalEvent the app loop accepts", () => {
  const { root } = mount();
  const el = patchTree(root, null, { k: "col", c: [{ k: "toggle", id: "dark", text: "Dark" }] });
  const events = [];
  attachDelegatedEvents(root, (e) => events.push(e));
  el.firstChild.firstChild.checked = true;
  fire(el.firstChild.firstChild, "change");
  assert.equal(events.length, 1);
  assert.equal(events[0].kind, "toggle");
  assert.deepEqual(normalizeEvent(events[0]), { kind: "toggle", id: "dark", value: "", checked: true, ok: true, status: 0 });
});

test("patchTree removes whitespace + placeholder children; frames never pile up", () => {
  const { doc, root } = mount();
  root.appendChild(new FakeNode(doc)); // whitespace text node
  const p = root.appendChild(doc.createElement("p"));
  p.textContent = "Loading…";
  root.appendChild(new FakeNode(doc));
  const unmounted = [];
  const ctx = { onIslandUnmount: (_el, n) => unmounted.push(n.island) };
  let first = null;
  for (let i = 0; i < 4; i += 1) {
    const r = patchTree(root, null, { k: "col", c: [{ k: "text", text: `frame ${i}` }, { k: "island", island: "clock" }] }, ctx);
    first ??= r;
    assert.equal(r, first, "owned root is reused");
    assert.equal(root.children.length, 1, `frame ${i}: exactly one child element`);
    assert.equal(root.childNodes.length, 1, `frame ${i}: no stray text nodes`);
  }
  assert.equal(root.firstChild.firstChild.textContent, "frame 3");
  assert.deepEqual(unmounted, []);
  patchTree(root, null, null, ctx);
  assert.equal(root.childNodes.length, 0);
  assert.deepEqual(unmounted, ["clock"], "owned islands unmount");
});

test("kept islands get onIslandUpdate(el, nextNode); changed islands remount", () => {
  const { root } = mount();
  const log = [];
  const ctx = {
    onIslandMount: (_el, n) => log.push(`mount:${n.value}`),
    onIslandUpdate: (_el, n) => log.push(`update:${n.value}`),
    onIslandUnmount: (_el, n) => log.push(`unmount:${n.value}`),
  };
  const tree = (value, chunk = "/c.wasm") => ({ k: "col", c: [{ k: "island", island: "chart", chunk, value }] });
  patchTree(root, null, tree("a"), ctx);
  const el = root.firstChild.firstChild;
  patchTree(root, null, tree("b"), ctx);
  assert.equal(root.firstChild.firstChild, el);
  patchTree(root, null, tree("c", "/d.wasm"), ctx);
  assert.deepEqual(log, ["mount:a", "update:b", "unmount:b", "mount:c"]);
});

test("isSafeUrl rejects empty hosts exactly like sal-ui isSafeHref", () => {
  for (const bad of ["https://@x", "https://?x", "https://#x", "http://@evil.test/", "https:///x", "http://"]) {
    assert.equal(isSafeUrl(bad), false, bad);
  }
  for (const ok of ["https://x.test/", "http://a@b.test/", "/", "/a", "#x", "?q", "./a", "../a"]) {
    assert.equal(isSafeUrl(ok), true, ok);
  }
});

test("router navigate to the current URL is a no-op (no pushState, no onRoute)", () => {
  const { doc } = mount();
  const win = new FakeNode(doc);
  const calls = [];
  const setLoc = (h) => {
    const u = new URL(h, win.location?.href ?? "https://app.test/");
    win.location = { href: u.href, origin: u.origin, pathname: u.pathname, search: u.search, hash: u.hash };
  };
  setLoc("/docs?x=1#top");
  win.scrollTo = () => {};
  win.history = {
    pushState: (_s, _t, u) => { calls.push(["push", u]); setLoc(u); },
    replaceState: (_s, _t, u) => { calls.push(["replace", u]); setLoc(u); },
  };
  const routes = [];
  const router = createSpaRouter({ win, doc, onRoute: (p) => routes.push(p) });
  assert.deepEqual(calls, [["replace", "/docs?x=1#top"]], "only the initial entry is tagged");
  calls.length = 0;
  assert.equal(router.navigate("/docs?x=1#top"), false);
  assert.equal(router.navigate("https://app.test/docs?x=1#top", { replace: true }), false);
  assert.deepEqual(calls, []);
  assert.deepEqual(routes, []);
  assert.equal(router.navigate("/docs?x=1#other"), true);
  assert.deepEqual(calls, [["push", "/docs?x=1#other"]]);
  assert.deepEqual(routes, ["/docs?x=1"]);
  router.destroy();
});

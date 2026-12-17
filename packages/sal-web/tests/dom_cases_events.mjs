// Delegated event + SPA router cases for packages/sal-web/{dom,router}.mjs.
import assert from "node:assert/strict";
import { attachDelegatedEvents, patchTree } from "../dom.mjs";
import { createSpaRouter } from "../router.mjs";
import { FakeNode, fire, mount } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

function makeWin(doc, href) {
  const win = new FakeNode(doc);
  win.document = doc;
  win.scrolls = [];
  win.calls = [];
  win.scrollTo = (x, y) => win.scrolls.push([x, y]);
  const setLoc = (h) => {
    const u = new URL(h, win.location?.href ?? href);
    win.location = { href: u.href, origin: u.origin, pathname: u.pathname, search: u.search, hash: u.hash };
  };
  setLoc(href);
  win.setLoc = setLoc;
  win.history = {
    pushState: (_s, _t, u) => { win.calls.push(["push", u]); setLoc(u); },
    replaceState: (_s, _t, u) => { win.calls.push(["replace", u]); setLoc(u); },
  };
  return win;
}


test("delegated events emit SalEvent objects", () => {
  const { root } = mount();
  const events = [];
  const prefetched = [];
  const el = patchTree(root, null, { k: "col", c: [
    { k: "button", id: "go", text: "Go" }, { k: "button", id: "off", text: "Off", disabled: true },
    { k: "input", id: "q", value: "" }, { k: "toggle", id: "dark", text: "Dark" },
    { k: "link", id: "nav", href: "/docs", text: "Docs" }, { k: "button", text: "no id" },
  ] });
  const detach = attachDelegatedEvents(root, (e) => events.push(e), { onPrefetch: (h) => prefetched.push(h) });
  const [go, off, input, toggle, link, anon] = el.childNodes;
  fire(go, "click");
  fire(off, "click");
  fire(anon, "click");
  input.value = "abc";
  fire(input, "input");
  fire(input, "keydown", { key: "Enter" });
  toggle.firstChild.checked = true;
  fire(toggle.firstChild, "change");
  fire(link, "click");
  fire(link, "pointerenter", { bubbles: false });
  fire(link, "focusin");
  const ev = (kind, id, value = "", checked = false) => ({ kind, id, value, checked, ok: true, status: 0 });
  assert.deepEqual(events, [ev("click", "go"), ev("input", "q", "abc"), ev("submit", "q", "abc"),
    ev("toggle", "dark", "", true), ev("click", "nav", "/docs")]);
  assert.deepEqual(prefetched, ["/docs"]);
  detach();
  fire(go, "click");
  assert.equal(events.length, 5);
  assert.equal(root.listeners.length, 0);
});

test("SPA router: interception, popstate, modifier bypass, destroy", () => {
  const { doc, root } = mount();
  const win = makeWin(doc, "https://app.test/");
  const routes = [];
  const prefetched = [];
  const router = createSpaRouter({ win, doc, onRoute: (p) => routes.push(p), onPrefetch: (p) => prefetched.push(p) });
  const a = (href, attrs = {}) => {
    const el = root.appendChild(doc.createElement("a"));
    el.setAttribute("href", href);
    for (const [k, v] of Object.entries(attrs)) el.setAttribute(k, v);
    return el.appendChild(doc.createElement("span")); // click lands on a child
  };
  const internal = a("/docs?x=1");
  let ev = fire(internal, "click");
  assert.equal(ev.defaultPrevented, true);
  assert.deepEqual(win.calls.at(-1), ["push", "/docs?x=1"]);
  assert.deepEqual(routes, ["/docs?x=1"]);
  assert.deepEqual(win.scrolls, [[0, 0]]);
  assert.equal(router.currentPath(), "/docs?x=1");
  for (const mod of ["metaKey", "ctrlKey", "shiftKey", "altKey"]) {
    assert.equal(fire(internal, "click", { [mod]: true }).defaultPrevented, false, mod);
  }
  assert.equal(fire(internal, "click", { button: 1 }).defaultPrevented, false);
  for (const el of [a("/x", { target: "_blank" }), a("/x", { download: "" }), a("https://other.test/x"),
    a("mailto:a@b.c"), a("#frag"), a("/x", { rel: "external" })]) {
    assert.equal(fire(el, "click").defaultPrevented, false);
  }
  assert.equal(routes.length, 1);
  fire(a("https://app.test/abs"), "click");
  assert.deepEqual(routes.at(-1), "/abs");
  win.setLoc("/back?y=2");
  fire(win, "popstate");
  assert.equal(routes.at(-1), "/back?y=2");
  assert.equal(router.navigate("/r", { replace: true }), true);
  assert.deepEqual(win.calls.at(-1), ["replace", "/r"]);
  assert.equal(router.navigate("https://evil.test/"), false);
  assert.equal(router.navigate("javascript:alert(1)"), false);
  const hover = a("/pre");
  fire(hover, "pointerenter", { bubbles: false });
  fire(hover, "focusin");
  assert.deepEqual(prefetched, ["/pre"]);
  router.destroy();
  ev = fire(internal, "click");
  assert.equal(ev.defaultPrevented, false);
  assert.equal(win.listeners.length, 0);
  assert.equal(doc.listeners.length, 0);
});

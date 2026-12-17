// SPA router scroll cases (1/2): scroll-to-top, Back/Forward restoration, `#hash` anchors.
import assert from "node:assert/strict";
import { createSpaRouter } from "../router.mjs";
import { FakeNode, fire, mount } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

// A window whose history keeps a real entry stack (state + url) so Back/Forward can be simulated.
export function makeWin(doc, href) {
  const win = new FakeNode(doc);
  const stack = [{ state: null, url: href }];
  let at = 0;
  Object.assign(win, { document: doc, scrollX: 0, scrollY: 0, scrolls: [], calls: [] });
  win.scrollTo = (x, y) => { win.scrolls.push([x, y]); win.scrollX = x; win.scrollY = y; };
  const setLoc = (h) => {
    const u = new URL(h, win.location?.href ?? href);
    win.location = { href: u.href, origin: u.origin, pathname: u.pathname, search: u.search, hash: u.hash };
  };
  setLoc(href);
  win.history = {
    scrollRestoration: "auto",
    get state() { return stack[at].state; },
    pushState: (s, _t, u) => { win.calls.push(["push", u, s]); stack.splice(at + 1, Infinity, { state: s, url: u }); at += 1; setLoc(u); },
    replaceState: (s, _t, u) => { win.calls.push(["replace", u, s]); stack[at] = { state: s, url: u }; setLoc(u); },
    go: (n) => { at += n; setLoc(stack[at].url); fire(win, "popstate", { state: stack[at].state }); },
  };
  return win;
}

export function anchors(doc) {
  const hits = [];
  doc.getElementById = (id) => (id === "sec 2" || id === "top" ? { scrollIntoView: () => hits.push(id) } : null);
  return hits;
}

test("router tags entries, scrolls new pages to the top, restores Back/Forward positions", () => {
  const { doc } = mount();
  const win = makeWin(doc, "https://app.test/");
  const routes = [];
  const router = createSpaRouter({ win, doc, onRoute: (p) => routes.push([p, win.scrolls.length]) });
  assert.equal(win.history.scrollRestoration, "manual");
  assert.deepEqual(win.history.state, { sal: 1, __salIdx: 0 });
  win.scrollTo(0, 500); // reader scrolls the home page
  win.scrolls.length = 0;
  assert.equal(router.navigate("/a"), true);
  assert.deepEqual(win.history.state, { sal: 1, __salIdx: 1 });
  assert.deepEqual(win.scrolls, [[0, 0]], "new page starts at the top");
  assert.deepEqual(routes.at(-1), ["/a", 0], "onRoute runs before scrolling");
  win.scrollTo(10, 120);
  win.history.go(-1);
  assert.deepEqual(routes.at(-1)[0], "/");
  assert.deepEqual(win.scrolls.at(-1), [0, 500], "Back restores the home position");
  win.history.go(1);
  assert.deepEqual(win.scrolls.at(-1), [10, 120], "Forward restores /a");
  router.navigate("/b", { replace: true });
  assert.deepEqual(win.history.state, { sal: 1, __salIdx: 1 }, "replace keeps the entry index");
  assert.deepEqual(win.scrolls.at(-1), [0, 0]);
  router.destroy();
  assert.equal(win.history.scrollRestoration, "auto");
});

test("router #hash: navigate scrolls to the exact id, hash-only changes jump, Back keeps positions", () => {
  const { doc } = mount();
  const hits = anchors(doc);
  const win = makeWin(doc, "https://app.test/docs");
  const routes = [];
  const router = createSpaRouter({ win, doc, onRoute: (p) => routes.push(p) });
  assert.equal(router.navigate("/guide#sec%202"), true);
  assert.deepEqual(hits, ["sec 2"]);
  assert.deepEqual(win.scrolls, [], "an anchor hit does not also scroll to the top");
  assert.equal(router.navigate("/guide#sec%202"), false, "same URL is still a no-op");
  win.scrollY = 300;
  assert.equal(router.navigate("/guide#top"), true, "hash-only change jumps");
  assert.deepEqual(hits, ["sec 2", "top"]);
  assert.equal(router.navigate("/guide#missing"), true);
  assert.deepEqual(win.scrolls, [[0, 0]], "unknown anchor falls back to the top");
  win.history.go(-1);
  assert.deepEqual(win.scrolls.at(-1), [0, 300], "saved position beats the #top anchor");
  assert.deepEqual(routes, ["/guide", "/guide", "/guide", "/guide"]);
  router.destroy();
});

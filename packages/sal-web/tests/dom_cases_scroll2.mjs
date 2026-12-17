// SPA router scroll cases (2/2): untagged entries, opt-out, bounded memory, safe anchors.
import assert from "node:assert/strict";
import { createSpaRouter, scrollToHash } from "../router.mjs";
import { SCROLL_SLOTS, createScrollMemory } from "../router_scroll.mjs";
import { fire, mount } from "./dom_shim.mjs";
import { anchors, makeWin } from "./dom_cases_scroll.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

test("popstate onto an untagged entry tags it; scrollToTop:false leaves scrolling + history alone", () => {
  const { doc } = mount();
  const hits = anchors(doc);
  const win = makeWin(doc, "https://app.test/");
  const router = createSpaRouter({ win, doc });
  win.history.pushState(null, "", "/#top"); // native `#frag` link: browser-made entry
  win.calls.length = 0;
  fire(win, "popstate", { state: null });
  assert.equal(win.calls[0][0], "replace");
  assert.ok(win.calls[0][2].__salIdx >= 1, "fresh index");
  assert.deepEqual(hits, ["top"], "no saved position: the anchor wins");
  router.destroy();
  const quiet = makeWin(doc, "https://app.test/");
  const r2 = createSpaRouter({ win: quiet, doc, scrollToTop: false });
  r2.navigate("/x");
  quiet.history.go(-1);
  assert.deepEqual(quiet.scrolls, []);
  assert.equal(quiet.history.scrollRestoration, "auto");
  assert.deepEqual(quiet.calls.map((c) => c[0]), ["push"]);
  r2.destroy();
});

test("scroll memory is bounded; scrollToHash never uses selectors", () => {
  const { doc } = mount();
  const win = makeWin(doc, "https://app.test/");
  const mem = createScrollMemory(win, doc, true);
  for (let i = 0; i < SCROLL_SLOTS * 2; i += 1) mem.pushState(`/p${i}`);
  assert.equal(mem.saved.size, SCROLL_SLOTS);
  doc.querySelector = () => { throw new Error("selectors must not be used"); };
  const seen = [];
  doc.getElementById = (id) => { seen.push(id); return null; };
  for (const h of ["", "#", "#a\"]", "#%E0%A4%A", "#x,y"]) assert.equal(scrollToHash(doc, h), false, h);
  assert.deepEqual(seen, ["a\"]", "%E0%A4%A", "x,y"]);
  assert.equal(scrollToHash(null, "#a"), false);
});

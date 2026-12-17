// set_theme / set_timeout / cancel_timer / focus / scroll_to / set_meta command cases.
import assert from "node:assert/strict";
import { createCommandRunner } from "../cmds.mjs";
import { el, fakeDoc, fakeTimers, fakeWin, selectors } from "./cmds_ux_mocks.mjs";

export const cases = [];
const test = (name, fn) => cases.push({ name, fn });

function setup(extra = {}) {
  const events = [], doc = fakeDoc(), root = el("div"), timers = fakeTimers();
  doc.body.appendChild(root);
  const r = createCommandRunner({ win: fakeWin(), doc, root, dispatch: (ev) => events.push(ev), ...timers, ...extra });
  return { r, events, doc, root, timers };
}

test("set_theme: dark/light/system only, on <html> and root", async () => {
  const { r, doc, root } = setup();
  await r.run({ k: "set_theme", value: "light" });
  assert.equal(doc.documentElement.getAttribute("data-sal-theme"), "light");
  assert.equal(root.getAttribute("data-sal-theme"), "light");
  await r.run({ k: "set_theme", value: "evil\" onload=x" });
  await r.run({ k: "set_theme", value: "DARK" });
  assert.equal(root.getAttribute("data-sal-theme"), "light", "unknown themes are ignored");
  await r.run({ k: "set_theme", value: "system" });
  assert.equal(root.getAttribute("data-sal-theme"), "dark", "system without a light preference");
  const lit = setup({ win: fakeWin(undefined, { light: true }) });
  await lit.r.run({ k: "set_theme", value: "system" });
  assert.equal(lit.doc.documentElement.getAttribute("data-sal-theme"), "light");
  const bare = createCommandRunner({ win: {}, doc: {} });
  assert.equal(await bare.run({ k: "set_theme", value: "system" }), null, "no matchMedia / documentElement is fine");
});

test("set_timeout: clamp, replace same id, cancel, cap 64, dispose clears", async () => {
  const { r, events, timers } = setup();
  assert.equal(await r.run({ k: "set_timeout", id: "t", ms: 5_000_000 }), null);
  assert.equal([...timers.live.values()][0].ms, 3_600_000);
  await r.run({ k: "set_timeout", id: "t", ms: -5 });
  assert.equal(timers.live.size, 1, "same id replaces the pending timer");
  assert.equal([...timers.live.values()][0].ms, 0);
  await r.run({ k: "set_timeout", id: "u", ms: "abc" });
  await r.run({ k: "cancel_timer", id: "u" });
  timers.fireAll();
  assert.deepEqual(events, [{ kind: "timer", id: "t", value: "", checked: false, ok: true, status: 0 }]);
  for (let i = 0; i < 64; i += 1) await r.run({ k: "set_timeout", id: `x${i}`, ms: 10 });
  const over = await r.run({ k: "set_timeout", id: "x64", ms: 10 });
  assert.deepEqual([over.kind, over.ok, over.status], ["timer", false, 429]);
  assert.equal(timers.live.size, 64);
  r.dispose();
  assert.equal(timers.live.size, 0, "dispose clears every timer");
  timers.fireAll();
  assert.equal(events.length, 1);
});

test("set_timeout does not fire after the app is no longer live", async () => {
  let live = true;
  const { r, events, timers } = setup({ isLive: () => live });
  await r.run({ k: "set_timeout", id: "t", ms: 1 });
  const [h] = timers.live.keys();
  const { fn } = timers.live.get(h);
  live = false;
  fn();
  assert.equal(events.length, 0);
});

test("focus: exact data-sal-id match, hostile ids never reach a selector", async () => {
  const { r, root } = setup();
  const a = el("input", { "data-sal-id": "name" }), b = el("input", { "data-sal-id": "] , *" });
  root.appendChild(el("div")).children.push(a, b);
  selectors.length = 0;
  await r.run({ k: "focus", id: "name" });
  await r.run({ k: "focus", id: "] , *" });
  await r.run({ k: "focus", id: "nam" });
  await r.run({ k: "focus", id: "*" });
  assert.equal(a.focused, 1);
  assert.equal(b.focused, 1);
  assert.ok(selectors.every((s) => s === "[data-sal-id]"), JSON.stringify(selectors));
});

test("scroll_to: top, #id and id:<data-sal-id> with behavior", async () => {
  const win = fakeWin();
  const { r, root } = setup({ win });
  const sec = el("section", { id: "faq" }), card = el("div", { "data-sal-id": "c1" });
  root.appendChild(sec);
  root.appendChild(card);
  await r.run({ k: "scroll_to", target: "top", value: "smooth" });
  assert.deepEqual(win.scrolls, [{ top: 0, left: 0, behavior: "smooth" }]);
  await r.run({ k: "scroll_to", target: "#faq", value: "bogus" });
  await r.run({ k: "scroll_to", target: "id:c1", value: "smooth" });
  await r.run({ k: "scroll_to", target: "#fa", value: "smooth" });
  await r.run({ k: "scroll_to", target: "faq" });
  assert.deepEqual(sec.scrolled, [{ behavior: "auto" }]);
  assert.deepEqual(card.scrolled, [{ behavior: "smooth" }]);
});

test("set_meta: allowlisted names only, update or create, capped + control chars stripped", async () => {
  const { r, doc } = setup();
  const existing = el("meta", { name: "description", content: "old" });
  doc.head.appendChild(existing);
  await r.run({ k: "set_meta", key: "description", value: "new\u0000 text\n" });
  assert.equal(existing.getAttribute("content"), "new text");
  await r.run({ k: "set_meta", key: "og:title", value: "x".repeat(600) });
  const og = doc.head.children.find((m) => m.getAttribute("property") === "og:title");
  assert.equal(og.getAttribute("content").length, 512);
  for (const key of ["http-equiv", "refresh", "Content-Security-Policy", "description\"", "viewport", ""]) {
    await r.run({ k: "set_meta", key, value: "0;url=javascript:alert(1)" });
  }
  assert.equal(doc.head.children.length, 2, "unsafe meta names are never created");
  await r.run({ k: "set_meta", key: "robots", value: "noindex" });
  assert.equal(doc.head.children.at(-1).getAttribute("name"), "robots");
});

// Dialog, `aria` and `apollo_forms.css` cases for packages/sal-web/dom.mjs.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { attachDelegatedEvents, patchTree } from "../dom.mjs";
import { fire, mount } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);
const ev = (kind, id, value = "") => ({ kind, id, value, checked: false, ok: true, status: 0 });

test("dialog: open/close transitions (showModal + fallback), cancel/close -> one `close` event", () => {
  const { doc, root } = mount();
  const log = [];
  const make = doc.createElement.bind(doc);
  doc.createElement = (tag) => {
    const el = make(tag);
    if (tag === "dialog") {
      el.showModal = () => { log.push("showModal"); el.setAttribute("open", ""); };
      el.close = () => { log.push("close"); el.removeAttribute("open"); };
    }
    return el;
  };
  const tree = (open, aria = "") => ({ k: "col", c: [{ k: "dialog", id: "dlg", open, aria, text: "Title" }] });
  const dlg = patchTree(root, null, tree(true)).firstChild;
  assert.deepEqual(log, ["showModal"]);
  assert.equal(dlg.getAttribute("aria-label"), "Title");
  patchTree(root, null, tree(true, "Explicit"));
  assert.deepEqual(log, ["showModal"], "already open: no second showModal");
  assert.equal(dlg.getAttribute("aria-label"), "Explicit");
  const events = [];
  attachDelegatedEvents(root, (e) => events.push(e));
  const cancel = fire(dlg, "cancel", { bubbles: false });
  assert.equal(cancel.defaultPrevented, true, "Esc does not close: SAL owns `open`");
  fire(dlg, "close", { bubbles: false }); // same frame: deduped
  assert.deepEqual(events, [ev("close", "dlg")]);
  patchTree(root, null, tree(false));
  assert.deepEqual(log, ["showModal", "close"]);
  fire(dlg, "close", { bubbles: false }); // SAL closed it: no event
  assert.equal(events.length, 1);
  patchTree(root, null, tree(true));
  fire(dlg, "close", { bubbles: false }); // closed by the page (form method=dialog) while SAL says open
  assert.deepEqual(events, [ev("close", "dlg"), ev("close", "dlg")]);
  doc.createElement = make;
  const plain = patchTree(mount().root, null, { k: "dialog", open: true });
  assert.equal(plain.hasAttribute("open"), true, "no showModal: `open` attribute fallback");
  patchTree(plain.parentNode, null, { k: "dialog", open: false });
  assert.equal(plain.hasAttribute("open"), false);
});

test("aria prop sets/removes aria-label on any node; input falls back to placeholder", () => {
  const { root } = mount();
  const tree = (aria) => ({ k: "row", aria, c: [{ k: "button", text: "x", aria }, { k: "input", placeholder: "Find", aria },
    { k: "divider", aria }, { k: "image", src: "/a.png", aria }] });
  const el = patchTree(root, null, tree("Toolbar"));
  assert.deepEqual([el, ...el.childNodes].map((n) => n.getAttribute("aria-label")), Array(5).fill("Toolbar"));
  patchTree(root, null, tree(""));
  assert.deepEqual([el, ...el.childNodes].map((n) => n.getAttribute("aria-label")), [null, null, "Find", null, null]);
  patchTree(root, null, tree(42));
  assert.equal(el.getAttribute("aria-label"), null, "non-string aria is ignored");
});

test("apollo_forms.css styles every form class (dialog backdrop, divider rule)", () => {
  const css = readFileSync(new URL("../apollo_forms.css", import.meta.url), "utf8");
  for (const cls of [".sal-textarea", ".sal-select", ".sal-dialog::backdrop", ".sal-dialog[open]", ".sal-divider"]) {
    assert.ok(css.includes(cls), cls);
  }
  assert.match(css, /\.sal-divider \{[^}]*border: 0;[^}]*border-top: 1px solid var\(--sal-border\);/);
  assert.match(readFileSync(new URL("../apollo.css", import.meta.url), "utf8"), /@import url\("\.\/apollo_forms\.css"\);/);
});

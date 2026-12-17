// Blind-audit LOW regressions: closed-dialog CSS, `close` re-arm, button/link children parity.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { attachDelegatedEvents, patchTree } from "../dom.mjs";
import { CONTAINERS } from "../dom_style.mjs";
import { fire, mount, tags } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

test("apollo_forms.css hides a closed dialog regardless of surface utilities", () => {
  const css = readFileSync(new URL("../apollo_forms.css", import.meta.url), "utf8");
  assert.match(css, /\.sal-dialog:not\(\[open\]\) \{ display: none; \}/);
});

test("dialog `close` re-arms after a microtask when SAL answers without re-rendering", async () => {
  const { root } = mount();
  const dlg = patchTree(root, null, { k: "col", c: [{ k: "dialog", id: "dlg", open: true }] }).firstChild;
  const events = [];
  attachDelegatedEvents(root, (e) => events.push(e.kind));
  fire(dlg, "cancel", { bubbles: false });
  fire(dlg, "close", { bubbles: false });
  assert.deepEqual(events, ["close"], "same task: deduped");
  await Promise.resolve();
  fire(dlg, "cancel", { bubbles: false }); // SAL replied "" (no frame): the next Esc still reports
  assert.deepEqual(events, ["close", "close"]);
});

test("button and link accept children like sal-ui acceptsChildren; text-only still renders text", () => {
  assert.ok(CONTAINERS.has("button") && CONTAINERS.has("link"));
  const { root } = mount();
  const icon = { k: "image", src: "/i.svg", alt: "" };
  const tree = (withKids) => ({ k: "row", c: [
    { k: "button", id: "b", text: "Save", c: withKids ? [icon, { k: "text", text: "Save" }] : [] },
    { k: "link", href: "/docs", text: "Docs", c: withKids ? [icon, { k: "text", text: "Docs" }] : [] },
  ] });
  const row = patchTree(root, null, tree(false));
  const [btn, link] = row.childNodes;
  assert.deepEqual([btn.textContent, link.textContent], ["Save", "Docs"]);
  assert.deepEqual([btn.childNodes.length, link.childNodes.length], [0, 0]);
  patchTree(root, null, tree(true));
  assert.equal(row.childNodes[0], btn, "button element reused");
  assert.deepEqual([tags(btn), tags(link)], [["img", "span"], ["img", "span"]]);
  assert.deepEqual([btn.textContent, link.textContent], ["Save", "Docs"], "text comes from the child");
  assert.equal(link.getAttribute("href"), "/docs");
  patchTree(root, null, tree(false));
  assert.deepEqual([btn.childNodes.length, btn.textContent, link.textContent], [0, "Save", "Docs"]);
  const fresh = patchTree(mount().root, null, tree(true));
  assert.deepEqual(tags(fresh.childNodes[0]), ["img", "span"], "initial render builds button children");
});

test("clicking an icon / label child of a button or link emits the parent click", () => {
  const { root } = mount();
  const row = patchTree(root, null, { k: "row", c: [
    { k: "button", id: "b", c: [{ k: "image", src: "/i.svg" }, { k: "text", text: "Save" }] },
    { k: "link", id: "l", href: "/docs", c: [{ k: "text", text: "Docs" }] },
    { k: "box", id: "x", c: [{ k: "text", text: "plain" }] },
  ] });
  const events = [];
  attachDelegatedEvents(root, (e) => events.push([e.kind, e.id, e.value]));
  fire(row.childNodes[0].childNodes[0], "click");
  fire(row.childNodes[0].childNodes[1], "click");
  fire(row.childNodes[1].childNodes[0], "click");
  fire(row.childNodes[2].childNodes[0], "click");
  assert.deepEqual(events, [["click", "b", ""], ["click", "b", ""], ["click", "l", "/docs"]]);
});

test("islands inside a button get unmounted when it switches back to text", () => {
  const { root } = mount();
  const unmounted = [];
  const ctx = { onIslandUnmount: (_el, node) => unmounted.push(node.id) };
  const tree = (withKids) => ({ k: "button", id: "b", text: "Go", c: withKids ? [{ k: "island", id: "i", island: "x", chunk: "/x.js" }] : [] });
  patchTree(root, null, tree(true), ctx);
  patchTree(root, null, tree(false), ctx);
  assert.deepEqual(unmounted, ["i"]);
  assert.equal(root.firstChild.textContent, "Go");
});

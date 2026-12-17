// Render + keyed reconciliation cases for packages/sal-web/dom.mjs.
import assert from "node:assert/strict";
import { patchTree, UI_KINDS } from "../dom.mjs";
import { mount, tags } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

test("initial render of the 17 original UiNode kinds (+5 form kinds in dom_cases_forms)", () => {
  const { root } = mount();
  const mounted = [];
  const tree = { k: "col", s: { gap: "md", pad: 4 }, c: [
    { k: "row", c: [{ k: "text", text: "inline" }] },
    { k: "stack" }, { k: "scroll" }, { k: "grid", s: { cols: 3 } }, { k: "box", s: { surface: "glass" } },
    { k: "text", text: "para", s: { tone: "muted" } },
    { k: "heading", text: "H", level: 9 }, { k: "heading", text: "H", level: 0 }, { k: "heading", text: "H" },
    { k: "button", id: "go", text: "Go", disabled: true },
    { k: "input", id: "q", value: "v", placeholder: "Search" },
    { k: "toggle", id: "t", text: "Dark", checked: true },
    { k: "link", href: "/docs", text: "Docs" },
    { k: "code", text: "let x = 1" }, { k: "badge", text: "new" },
    { k: "image", src: "https://cdn.test/a.png", alt: "A" },
    { k: "island", id: "isl", island: "chart", chunk: "/c/chart.js" },
    { k: "spacer" },
  ] };
  assert.equal(UI_KINDS.length, 22);
  const el = patchTree(root, null, tree, { onIslandMount: (e, n) => mounted.push([e, n.island]) });
  assert.equal(el.className, "sal-col sal-pad-4 sal-gap-3");
  assert.deepEqual(tags(el), ["div", "div", "div", "div", "div", "p", "h4", "h1", "h2", "button", "input",
    "label", "a", "pre", "span", "img", "div", "div"]);
  const [row, stack, scroll, grid, box, text, h4, , h2, btn, input, toggle, link, code, badge, img, island, spacer] = el.childNodes;
  assert.equal(row.firstChild.tagName, "SPAN");
  assert.equal(stack.className, "sal-stack");
  assert.equal(scroll.className, "sal-scroll");
  assert.equal(grid.className, "sal-grid sal-cols-3");
  assert.equal(box.className, "sal-box sal-surface-glass");
  assert.equal(text.className, "sal-text sal-tone-muted");
  assert.equal(h4.className, "sal-heading sal-h4");
  assert.equal(h2.textContent, "H");
  assert.equal(btn.getAttribute("type"), "button");
  assert.equal(btn.disabled, true);
  assert.equal(btn.getAttribute("data-sal-id"), "go");
  assert.equal(input.getAttribute("type"), "text");
  assert.equal(input.value, "v");
  assert.equal(input.getAttribute("placeholder"), "Search");
  assert.deepEqual(tags(toggle), ["input", "span"]);
  assert.equal(toggle.firstChild.getAttribute("type"), "checkbox");
  assert.equal(toggle.firstChild.checked, true);
  assert.equal(toggle.lastChild.textContent, "Dark");
  assert.equal(link.getAttribute("href"), "/docs");
  assert.equal(code.firstChild.tagName, "CODE");
  assert.equal(code.textContent, "let x = 1");
  assert.equal(badge.className, "sal-badge");
  assert.equal(img.getAttribute("src"), "https://cdn.test/a.png");
  assert.equal(img.getAttribute("loading"), "lazy");
  assert.equal(img.getAttribute("decoding"), "async");
  assert.equal(img.getAttribute("alt"), "A");
  assert.equal(island.getAttribute("data-sal-island"), "chart");
  assert.equal(island.getAttribute("data-sal-chunk"), "/c/chart.js");
  assert.equal(spacer.getAttribute("aria-hidden"), "true");
  assert.deepEqual(mounted, [[island, "chart"]]);
});

test("keyed reorder reuses existing DOM nodes", () => {
  const { root } = mount();
  const item = (key) => ({ k: "text", key, text: `item ${key}` });
  const v1 = { k: "col", c: [item("a"), item("b"), item("c")] };
  const col = patchTree(root, null, v1);
  const [a, b, c] = col.childNodes;
  const writes = a.textWrites;
  const v2 = { k: "col", c: [item("c"), item("a"), item("d")] };
  assert.equal(patchTree(root, v1, v2), col);
  assert.equal(col.childNodes.length, 3);
  assert.equal(col.childNodes[0], c);
  assert.equal(col.childNodes[1], a);
  assert.equal(col.childNodes[2].textContent, "item d");
  assert.equal(b.parentNode, null);
  assert.equal(a.textWrites, writes, "unchanged text is not rewritten");
  assert.equal(c.getAttribute("data-sal-key"), "c");
  // unkeyed children match in order, kind changes replace the element
  const v3 = { k: "col", c: [{ k: "text", text: "x" }, { k: "badge", text: "y" }] };
  const v4 = { k: "col", c: [{ k: "text", text: "x2" }, { k: "button", text: "y" }] };
  patchTree(root, v2, v3);
  const [t1, b1] = col.childNodes;
  patchTree(root, v3, v4);
  assert.equal(col.childNodes[0], t1);
  assert.equal(t1.textContent, "x2");
  assert.notEqual(col.childNodes[1], b1);
  assert.equal(col.childNodes[1].tagName, "BUTTON");
});

// XSS, input preservation and island lifecycle cases for packages/sal-web/dom.mjs.
import assert from "node:assert/strict";
import { computeClassName, isSafeUrl, patchTree } from "../dom.mjs";
import { mount } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);

test("XSS: unsafe URLs, unknown style tokens, HTML-like text", () => {
  for (const bad of ["javascript:alert(1)", "JaVaScRiPt:alert(1)", " javascript:alert(1)", "java\tscript:x",
    "data:text/html,<script>alert(1)</script>", "vbscript:msgbox", "//evil.test/x", "/\\evil.test", "", null, 42,
    "mailto:a@b.c", "http://"]) {
    assert.equal(isSafeUrl(bad), false, `rejects ${JSON.stringify(bad)}`);
  }
  for (const good of ["/docs", "./a", "../b", "#top", "?q=1", "http://x.test/", "https://x.test/a?b#c"]) {
    assert.equal(isSafeUrl(good), true, `allows ${good}`);
  }
  const { root } = mount();
  const evil = "<img src=x onerror=alert(1)>";
  const el = patchTree(root, null, { k: "col", c: [
    { k: "link", href: "javascript:alert(1)", text: evil },
    { k: "image", src: "data:text/html,<script>alert(1)</script>" },
    { k: "text", text: evil, s: { tone: "evil\" onload=\"x", pad: 99, cols: "3 x", gap: "__proto__", grow: "yes", maxW: "constructor" } },
    { k: "<script>", c: [{ k: "text", text: "x" }] },
  ] });
  const [link, img, text, unknown] = el.childNodes;
  assert.equal(link.hasAttribute("href"), false);
  assert.equal(link.textContent, evil);
  assert.equal(link.childNodes.length, 0, "no parsed children");
  assert.equal(img.hasAttribute("src"), false);
  assert.equal(text.className, "sal-text");
  assert.equal(text.textContent, evil);
  assert.equal(unknown.className, "sal-box");
  assert.equal(computeClassName({ k: "grid", s: { cols: 13, weight: 700, size: "xl", mono: true } }),
    "sal-grid sal-size-xl sal-weight-bold sal-mono");
  // a previously safe href is removed when it turns unsafe
  patchTree(root, null, { k: "col", c: [{ k: "link", href: "javascript:alert(2)", text: "x" }] });
  patchTree(root, null, { k: "col", c: [{ k: "link", href: "https://ok.test/", text: "x" }] });
  assert.equal(el.firstChild.getAttribute("rel"), "noopener noreferrer");
  patchTree(root, null, { k: "col", c: [{ k: "link", href: "data:x", text: "x" }] });
  assert.equal(el.firstChild.hasAttribute("href"), false);
});

test("input value + focus preservation", () => {
  const { root } = mount();
  const v1 = { k: "col", c: [{ k: "input", id: "q", value: "hello" }] };
  const input = patchTree(root, null, v1).firstChild;
  input.focus();
  input.selectionStart = 2;
  const writes = input.valueWrites;
  patchTree(root, v1, { k: "col", c: [{ k: "input", id: "q", value: "hello", placeholder: "Find" }] });
  assert.equal(root.firstChild.firstChild, input);
  assert.equal(input.ownerDocument.activeElement, input);
  assert.equal(input.valueWrites, writes, "unchanged value not re-assigned");
  assert.equal(input.selectionStart, 2);
  patchTree(root, null, { k: "col", c: [{ k: "input", id: "q", value: "hello!" }] });
  assert.equal(input.value, "hello!");
  assert.equal(input.hasAttribute("placeholder"), false);
});

test("island mount/unmount lifecycle hooks", () => {
  const { root } = mount();
  const log = [];
  const ctx = {
    onIslandMount: (el, n) => log.push(["mount", n.island, n.chunk, el.parentNode !== null]),
    onIslandUnmount: (_el, n) => log.push(["unmount", n.island, n.chunk]),
  };
  const isl = (island, chunk) => ({ k: "island", key: island, island, chunk });
  patchTree(root, null, { k: "col", c: [isl("a", "1"), { k: "box", c: [isl("b", "1")] }] }, ctx);
  assert.deepEqual(log.splice(0), [["mount", "a", "1", true], ["mount", "b", "1", true]]);
  const host = root.firstChild.firstChild;
  host.appendChild(root.ownerDocument.createElement("canvas")); // host-owned content
  patchTree(root, null, { k: "col", c: [isl("a", "1"), { k: "box", c: [isl("b", "1")] }] }, ctx);
  assert.deepEqual(log, [], "unchanged islands are left alone");
  assert.equal(host.childNodes.length, 1, "island internals untouched");
  patchTree(root, null, { k: "col", c: [isl("a", "2")] }, ctx);
  assert.deepEqual(log.splice(0), [["unmount", "b", "1"], ["unmount", "a", "1"], ["mount", "a", "2", true]]);
  patchTree(root, null, null, ctx);
  assert.deepEqual(log.splice(0), [["unmount", "a", "2"]]);
  assert.equal(root.childNodes.length, 0);
});

// Form-kind cases for packages/sal-web/dom.mjs: textarea, select/option, dialog, divider.
import assert from "node:assert/strict";
import { attachDelegatedEvents, patchTree, UI_KINDS } from "../dom.mjs";
import { fire, mount, tags } from "./dom_shim.mjs";

export const cases = [];
const test = (name, fn) => cases.push([name, fn]);
const ev = (kind, id, value = "") => ({ kind, id, value, checked: false, ok: true, status: 0 });

test("form kinds: textarea, select/option, dialog, divider render semantic tags + classes", () => {
  const { root } = mount();
  for (const k of ["textarea", "select", "option", "dialog", "divider"]) assert.ok(UI_KINDS.includes(k), k);
  const el = patchTree(root, null, { k: "col", c: [
    { k: "textarea", id: "bio", value: "hi", placeholder: "About you", disabled: true },
    { k: "select", id: "lang", value: "fr", c: [{ k: "option", value: "en", text: "English" },
      { k: "option", value: "fr", text: "Français" }, { k: "option", value: "de", text: "Deutsch", disabled: 1 }] },
    { k: "dialog", id: "dlg", text: "Confirm", c: [{ k: "text", text: "Sure?" }] }, { k: "divider", s: { pad: "sm" } },
  ] });
  assert.deepEqual(tags(el), ["textarea", "select", "dialog", "hr"]);
  const [ta, sel, dlg, hr] = el.childNodes;
  assert.equal(ta.className, "sal-textarea");
  assert.equal(ta.value, "hi");
  assert.equal(ta.getAttribute("placeholder"), "About you");
  assert.equal(ta.getAttribute("type"), null);
  assert.equal(ta.disabled, true);
  assert.equal(sel.className, "sal-select");
  assert.deepEqual(tags(sel), ["option", "option", "option"]);
  assert.deepEqual(sel.childNodes.map((o) => [o.value, o.textContent, o.disabled]),
    [["en", "English", false], ["fr", "Français", false], ["de", "Deutsch", true]]);
  assert.equal(sel.value, "fr", "select value is set after its options");
  assert.equal(dlg.className, "sal-dialog");
  assert.equal(dlg.getAttribute("aria-label"), "Confirm");
  assert.equal(dlg.hasAttribute("open"), false);
  assert.equal(dlg.firstChild.tagName, "P");
  assert.equal(hr.className, "sal-divider sal-pad-2");
  assert.equal(hr.childNodes.length, 0);
});

test("textarea keeps focus + caret across patches and emits `input`; select emits `input` on change", () => {
  const { doc, root } = mount();
  const tree = (bio, lang) => ({ k: "col", c: [{ k: "textarea", id: "bio", value: bio },
    { k: "select", id: "lang", value: lang, c: [{ k: "option", value: "en", text: "EN" }, { k: "option", value: "fr", text: "FR" }] }] });
  const el = patchTree(root, null, tree("abc", "en"));
  const [ta, sel] = el.childNodes;
  ta.focus();
  ta.selectionStart = 1;
  const writes = ta.valueWrites;
  patchTree(root, null, tree("abc", "en"));
  assert.equal(el.childNodes[0], ta);
  assert.equal(doc.activeElement, ta);
  assert.equal(ta.selectionStart, 1, "caret untouched");
  assert.equal(ta.valueWrites, writes, "unchanged value is not rewritten");
  patchTree(root, null, tree("abcd", "fr"));
  assert.equal(ta.value, "abcd");
  assert.equal(sel.value, "fr");
  assert.equal(el.childNodes[1], sel);
  const events = [];
  attachDelegatedEvents(root, (e) => events.push(e));
  ta.value = "typed\nline";
  fire(ta, "input");
  fire(ta, "keydown", { key: "Enter" });
  sel.value = "en";
  fire(sel, "change");
  fire(sel, "input");
  assert.deepEqual(events, [ev("input", "bio", "typed\nline"), ev("input", "lang", "en")]);
});
